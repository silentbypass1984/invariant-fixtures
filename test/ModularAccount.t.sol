// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// ERC-7579 modular account fixture V2, one file, all mocks
// injected. V1 pinned the bare model (onlySelf management,
// executor == owner-equivalent, hook veto incl. own removal,
// sole-validator brick, postCheck revert rolls back the
// account nonce, onUninstall revert == permanent, flag set
// before onInstall, self-declared types). V2 answers the
// four adversarial-review questions; every bound was
// re-measured
// locally as a state-machine variant. Production-specific
// claims (which named account ships which feature) are NOT
// re-verified here -- no production source is in this repo;
// what is pinned is the conditional consequence of each
// feature, so porting means checking which variant a given
// account actually is. Corrections to the review's
// quantifiers, each pinned below:
//   A. Executor equivalence is execution-capability, not
//      signature-capability: an executor drains and (absent
//      a self-target ban) rewrites the module set, but it
//      cannot produce a validator signature, pass the
//      validator path, or authorize a UserOp. target!=self
//      isolates MANAGEMENT only, and only if no other
//      self-call gadget is reachable (a batch entry that
//      checks the outer caller and then loops unrestricted
//      inner calls reopens install/uninstall). It never
//      bounds ASSETS: direct transfer, and token
//      transfer/approve to an attacker, stay unbounded.
//   B. Hook irremovability is a conjunction: hook covers
//      BOTH execution paths AND management calldata AND
//      no independent recovery entry exists. Drop any
//      conjunct (executor path unhooked, management
//      unhooked, timelocked emergencyUninstallHook, native
//      fallback signer) and the self-protecting hook is
//      removable. Emergency removal is an implementation
//      feature, not a 7579 guarantee; its guardian holds
//      hook-removal power only, not fund disposition.
//      A pure veto hook (not dual-role) cannot move funds:
//      worst case is availability, no extractable amount
//      follows from the state machine.
//   C. "onUninstall revert == permanent" is the first V1
//      assertion to die in production-style variants. The
//      three tolerant styles (safe low-level call, try/catch
//      with recorded result, try-cleanup-then-clear) share
//      ONE revocation postcondition -- installed == false
//      regardless of cleanup -- and differ only in cleanup
//      observability and in interim authority: cleanup-
//      before-clear lets a dying executor spend inside its
//      own onUninstall, clear-first does not. Revocation
//      and module-internal cleanup are separate
//      postconditions. Sole-validator brick is likewise
//      non-universal: a root-removal guard or a native
//      fallback signer each break it, at the price of
//      root-rotation friction / a second trust root.
//      Install-time authority is ordering, not spec: flag-
//      before-callback lets an executor spend inside
//      onInstall; pending-then-installed does not.
//      Revocation never cancels an in-flight batch.
//   D. An ERC-7484-style registry attests (module, types,
//      attester threshold) at a point in time. It does not
//      guarantee role exclusivity (dual hook+executor
//      attestation installs in both roles and reenters in
//      preCheck), does not prove runtime behaviour (the
//      module can flip behaviour after attestation), and
//      provides no reentrancy isolation (a guard does).
//      Single-role is account POLICY, not registry output.
//      Nonce rollback is domain-scoped: V1's single-frame
//      account nonce rolls back with postCheck, so the
//      signature is reusable; under UserOp semantics the
//      EntryPoint sequence is consumed in the validation
//      phase, execution revert is caught by handleOps, and
//      the same UserOp can never replay while the outer
//      transaction commits. Whole-transaction revert and
//      validation failure consume nothing. Parallel nonce
//      keys are independent sequences.
// @dev Models, not production: guardian is an abstract
//      signature-authorized address, fallback signer is an
//      abstract native-owner path, registry attesters are
//      plain addresses, signatures are secret-hash digests.

uint256 constant MT_VALIDATOR = 1;
uint256 constant MT_EXECUTOR = 2;
uint256 constant MT_HOOK = 4;

enum UninstallModeV2 {
    Propagate, // V1: callback revert rolls back revocation
    SafeCall, // clear first, low-level call, ignore failure
    TryCatchRecord, // clear first, try/catch, record result
    CleanupThenClear // try cleanup while still installed, then clear
}

struct ConfigV2 {
    bool blockExecutorSelfTarget;
    bool hookOnExecutor;
    bool hookOnManagement;
    bool flagBeforeCallback;
    bool rootGuard;
    bool reentrancyGuard;
    bool enforceRegistry;
    bool singleRolePolicy;
    bool batchGadget;
    UninstallModeV2 uninstallMode;
}

interface IModuleV2 {
    function isModuleType(uint256 moduleType) external view returns (bool);
    function onInstall(bytes calldata data) external;
    function onUninstall(bytes calldata data) external;
}

interface IValidatorV2 {
    function validate(address target, uint256 value, bytes calldata data, uint256 nonce, bytes calldata sig)
        external
        view
        returns (bool);
}

interface IHookV2 {
    function preCheck(address caller, address target, uint256 value, bytes calldata data)
        external
        returns (bytes memory hookData);
    function postCheck(bytes calldata hookData) external;
}

interface IRegistryV2 {
    function isAttested(address module, uint256 moduleType) external view returns (bool);
}

// ---------------------------------------------------------- registry

contract Registry7484V2 is IRegistryV2 {
    uint256 public immutable threshold;
    mapping(address => bool) public isAttester;
    mapping(address => mapping(address => uint256)) public attestedMask; // attester => module => type bits
    mapping(address => uint256) public attesterCount;

    constructor(address[] memory attesters, uint256 threshold_) {
        threshold = threshold_;
        for (uint256 i = 0; i < attesters.length; i++) isAttester[attesters[i]] = true;
    }

    // Attested iff >= threshold attesters each attest this type.
    // Deliberately says nothing about exclusivity or behaviour.
    function isAttested(address module, uint256 moduleType) external view returns (bool) {
        return attesterCount[module] >= threshold && _maskVotes(module, moduleType) >= threshold;
    }

    function _maskVotes(address module, uint256 moduleType) internal view returns (uint256 votes) {
        // Model registry keeps the attester list implicit via
        // count; votes recomputed by caller-supplied scan is
        // out of scope, so store per-module type votes below.
        votes = typeVotes[module][moduleType];
    }

    mapping(address => mapping(uint256 => uint256)) public typeVotes;

    function attestTypes(address module, uint256[] calldata types) external {
        require(isAttester[msg.sender], "not attester");
        if (attestedMask[msg.sender][module] == 0) attesterCount[module]++;
        uint256 mask;
        for (uint256 i = 0; i < types.length; i++) {
            mask |= 1 << types[i];
            if ((attestedMask[msg.sender][module] >> types[i]) & 1 == 0) {
                typeVotes[module][types[i]]++;
            }
        }
        attestedMask[msg.sender][module] |= mask;
    }
}

// ---------------------------------------------------------- account

contract ModularAccountV2 {
    ConfigV2 public cfg;
    address public immutable guardian;
    address public immutable fallbackSigner;
    IRegistryV2 public immutable registry;
    address public entryPoint;
    address public hook;
    address public rootValidator;
    uint256 public nonce; // single-frame account nonce (V1 domain)
    uint256 public validationNonce; // consumed in validation phase
    uint256 public executionNonce; // consumed in execution frame
    uint256 public validatorCount;
    uint256 public executorCount;
    bool public lastCleanupOk;
    uint256 public cleanupAttempts;
    uint256 public emergencyEta;
    address public emergencyHook;
    uint256 public constant EMERGENCY_DELAY = 2 days;

    mapping(uint256 => mapping(address => bool)) public installed;
    mapping(uint256 => mapping(address => bool)) public pending;
    bool private _entered;

    modifier onlySelf() {
        require(msg.sender == address(this), "only self");
        _;
    }

    constructor(ConfigV2 memory cfg_, address guardian_, address fallbackSigner_, IRegistryV2 registry_) {
        cfg = cfg_;
        guardian = guardian_;
        fallbackSigner = fallbackSigner_;
        registry = registry_;
    }

    receive() external payable {}

    function isModuleInstalled(uint256 t, address m) external view returns (bool) {
        return installed[t][m];
    }

    function setEntryPoint(address ep) external onlySelf {
        entryPoint = ep;
    }

    function setRootValidator(address v) external onlySelf {
        require(installed[MT_VALIDATOR][v], "root not installed");
        rootValidator = v;
    }

    // ---- module lifecycle

    function installModule(uint256 t, address module) external onlySelf {
        require(!installed[t][module] && !pending[t][module], "already installed");
        require(IModuleV2(module).isModuleType(t), "wrong type");
        if (cfg.enforceRegistry) require(registry.isAttested(module, t), "not attested");
        if (cfg.singleRolePolicy) {
            require(
                !installed[MT_VALIDATOR][module] && !installed[MT_EXECUTOR][module] && !installed[MT_HOOK][module],
                "single role policy"
            );
        }
        if (t == MT_HOOK) require(hook == address(0), "hook slot taken");
        if (cfg.flagBeforeCallback) {
            _markInstalled(t, module);
            IModuleV2(module).onInstall(""); // revert propagates, atomic
        } else {
            pending[t][module] = true;
            IModuleV2(module).onInstall(""); // no authority yet
            pending[t][module] = false;
            _markInstalled(t, module);
        }
        if (t == MT_VALIDATOR && rootValidator == address(0)) rootValidator = module;
    }

    function _markInstalled(uint256 t, address module) internal {
        installed[t][module] = true;
        if (t == MT_HOOK) hook = module;
        if (t == MT_VALIDATOR) validatorCount++;
        if (t == MT_EXECUTOR) executorCount++;
    }

    function _clearInstalled(uint256 t, address module) internal {
        installed[t][module] = false;
        if (t == MT_HOOK && hook == module) hook = address(0);
        if (t == MT_HOOK && emergencyHook == module) {
            // A schedule must not revive if the same hook is
            // later reinstalled (found by the invariant handler).
            emergencyHook = address(0);
            emergencyEta = 0;
        }
        if (t == MT_VALIDATOR) validatorCount--;
        if (t == MT_EXECUTOR) executorCount--;
    }

    function uninstallModule(uint256 t, address module) external onlySelf {
        require(installed[t][module], "not installed");
        if (cfg.rootGuard && t == MT_VALIDATOR && module == rootValidator) {
            revert("root removal guarded");
        }
        UninstallModeV2 mode = cfg.uninstallMode;
        if (mode == UninstallModeV2.Propagate) {
            _clearInstalled(t, module);
            IModuleV2(module).onUninstall(""); // revert undoes clearing
            lastCleanupOk = true;
        } else if (mode == UninstallModeV2.SafeCall) {
            _clearInstalled(t, module);
            cleanupAttempts++;
            (bool ok,) = module.call{gas: 100_000}(abi.encodeCall(IModuleV2.onUninstall, ("")));
            lastCleanupOk = ok; // revocation stands either way
        } else if (mode == UninstallModeV2.TryCatchRecord) {
            _clearInstalled(t, module);
            cleanupAttempts++;
            try IModuleV2(module).onUninstall("") {
                lastCleanupOk = true;
            } catch {
                lastCleanupOk = false;
            }
        } else {
            // CleanupThenClear: module still installed (and, if
            // an executor, still authorised) during cleanup.
            cleanupAttempts++;
            try IModuleV2(module).onUninstall("") {
                lastCleanupOk = true;
            } catch {
                lastCleanupOk = false;
            }
            _clearInstalled(t, module);
        }
    }

    // ---- emergency hook removal: independent of the hook,
    //      guardian-authorised, timelocked. Removes ONLY the
    //      hook that was scheduled.
    function scheduleEmergencyUninstallHook() external {
        require(msg.sender == guardian, "only guardian");
        require(hook != address(0), "no hook");
        emergencyHook = hook;
        emergencyEta = block.timestamp + EMERGENCY_DELAY;
    }

    function cancelEmergencyUninstallHook() external {
        require(msg.sender == guardian, "only guardian");
        emergencyHook = address(0);
        emergencyEta = 0;
    }

    function executeEmergencyUninstallHook() external {
        require(msg.sender == guardian, "only guardian");
        require(emergencyHook != address(0) && emergencyHook == hook, "stale schedule");
        require(block.timestamp >= emergencyEta, "timelock");
        address h = hook;
        emergencyHook = address(0);
        emergencyEta = 0;
        _clearInstalled(MT_HOOK, h); // bypasses preCheck entirely
        cleanupAttempts++;
        try IModuleV2(h).onUninstall("") {
            lastCleanupOk = true;
        } catch {
            lastCleanupOk = false;
        }
    }

    // ---- execution paths

    function executeViaValidator(address validator, address target, uint256 value, bytes calldata data, bytes calldata sig)
        external
        returns (bytes memory)
    {
        require(installed[MT_VALIDATOR][validator], "validator not installed");
        require(IValidatorV2(validator).validate(target, value, data, nonce, sig), "validation failed");
        nonce++; // same frame as execution: postCheck revert undoes it
        return _execute(true, target, value, data);
    }

    function executeFromExecutor(address target, uint256 value, bytes calldata data) external returns (bytes memory) {
        require(installed[MT_EXECUTOR][msg.sender], "executor not installed");
        if (cfg.blockExecutorSelfTarget) require(target != address(this), "self target banned");
        return _execute(cfg.hookOnExecutor, target, value, data);
    }

    // Batch gadget: outer caller checked, inner calls loop
    // unrestricted -- including target == self. Models any
    // batch/multicall entry with that shape.
    function executeBatchFromExecutor(address[] calldata targets, uint256[] calldata values, bytes[] calldata datas)
        external
    {
        require(cfg.batchGadget, "no batch entry");
        require(installed[MT_EXECUTOR][msg.sender], "executor not installed");
        require(targets.length == values.length && values.length == datas.length, "length");
        for (uint256 i = 0; i < targets.length; i++) {
            (bool ok,) = targets[i].call{value: values[i]}(datas[i]);
            require(ok, "batch call failed");
        }
    }

    // Native fallback signer path (Safe-style): not routed
    // through the 7579 hook in this model.
    function executeViaFallback(address target, uint256 value, bytes calldata data) external returns (bytes memory) {
        require(fallbackSigner != address(0) && msg.sender == fallbackSigner, "only fallback signer");
        (bool ok, bytes memory ret) = target.call{value: value}(data);
        require(ok, "execution failed");
        return ret;
    }

    // ---- EntryPoint-facing split: validation phase and
    //      execution frame are different rollback domains.
    function validateOp(address validator, address target, uint256 value, bytes calldata data, bytes calldata sig, uint256 seq)
        external
    {
        require(msg.sender == entryPoint, "only entrypoint");
        require(installed[MT_VALIDATOR][validator], "validator not installed");
        require(IValidatorV2(validator).validate(target, value, data, seq, sig), "validation failed");
        validationNonce++; // persists if handleOps commits
    }

    function executeViaEntryPoint(address target, uint256 value, bytes calldata data) external returns (bytes memory) {
        require(msg.sender == entryPoint, "only entrypoint");
        executionNonce++; // execution frame: postCheck revert undoes it
        return _execute(true, target, value, data);
    }

    function _isManagement(address target, bytes memory data) internal view returns (bool) {
        if (target != address(this) || data.length < 4) return false;
        bytes4 sel = bytes4(data);
        return sel == this.installModule.selector || sel == this.uninstallModule.selector;
    }

    function _execute(bool pathHooked, address target, uint256 value, bytes memory data)
        internal
        returns (bytes memory)
    {
        if (cfg.reentrancyGuard) {
            require(!_entered, "reentrancy");
            _entered = true;
        }
        bool applyHook = pathHooked && hook != address(0) && (cfg.hookOnManagement || !_isManagement(target, data));
        bytes memory hookData;
        address h = hook;
        if (applyHook) hookData = IHookV2(h).preCheck(msg.sender, target, value, data);
        (bool ok, bytes memory ret) = target.call{value: value}(data);
        require(ok, "execution failed");
        if (applyHook) IHookV2(h).postCheck(hookData);
        if (cfg.reentrancyGuard) _entered = false;
        return ret;
    }
}

// ---------------------------------------------------------- EntryPoint

contract EntryPointV2 {
    mapping(address => mapping(uint192 => uint64)) public sequence; // sender => key => next seq
    uint256 public opsHandled;
    uint256 public opsExecutionReverted;

    function getNonce(address sender, uint192 key) external view returns (uint64) {
        return sequence[sender][key];
    }

    // Validation phase consumes the sequence; execution revert
    // is caught, handleOps still commits, sequence stays spent.
    function handleOp(
        ModularAccountV2 account,
        address validator,
        uint192 key,
        uint64 seq,
        address target,
        uint256 value,
        bytes calldata data,
        bytes calldata sig
    ) external returns (bool execOk) {
        _validateAndConsume(account, validator, key, seq, target, value, data, sig);
        opsHandled++;
        try account.executeViaEntryPoint(target, value, data) {
            execOk = true;
        } catch {
            execOk = false;
            opsExecutionReverted++;
        }
    }

    function _validateAndConsume(
        ModularAccountV2 account,
        address validator,
        uint192 key,
        uint64 seq,
        address target,
        uint256 value,
        bytes calldata data,
        bytes calldata sig
    ) internal {
        require(seq == sequence[address(account)][key], "bad sequence");
        account.validateOp(validator, target, value, data, sig, seq);
        sequence[address(account)][key] = seq + 1;
    }
}

contract OuterReverterV2 {
    function handleThenRevert(
        EntryPointV2 ep,
        ModularAccountV2 account,
        address validator,
        uint192 key,
        uint64 seq,
        address target,
        uint256 value,
        bytes calldata data,
        bytes calldata sig
    ) external {
        ep.handleOp(account, validator, key, seq, target, value, data, sig);
        revert("outer revert");
    }
}

// ---------------------------------------------------------- mocks

contract ValidatorV2 is IModuleV2, IValidatorV2 {
    bytes32 public immutable secret;
    uint256 public typeMask;
    bool public revertOnInstall;
    bool public revertOnUninstall;
    bool public cleanupDone;

    constructor(bytes32 secret_) {
        secret = secret_;
        typeMask = 1 << MT_VALIDATOR;
    }

    function setTypeMask(uint256 m) external { typeMask = m; }
    function setRevertOnInstall(bool b) external { revertOnInstall = b; }
    function setRevertOnUninstall(bool b) external { revertOnUninstall = b; }

    function expectedSig(address target, uint256 value, bytes calldata data, uint256 nonce_)
        public
        view
        returns (bytes memory)
    {
        return abi.encodePacked(keccak256(abi.encode(secret, nonce_, target, value, keccak256(data))));
    }

    function validate(address target, uint256 value, bytes calldata data, uint256 nonce_, bytes calldata sig)
        external
        view
        returns (bool)
    {
        return keccak256(sig) == keccak256(expectedSig(target, value, data, nonce_));
    }

    // ERC-1271-shaped: only the secret holder can produce this.
    function isValidSignature(bytes32 digest, bytes calldata sig) external view returns (bool) {
        return keccak256(sig) == keccak256(abi.encodePacked(keccak256(abi.encode(secret, digest))));
    }

    function isModuleType(uint256 t) external view returns (bool) {
        return (typeMask >> t) & 1 == 1;
    }

    function onInstall(bytes calldata) external {
        require(!revertOnInstall, "install refused");
    }

    function onUninstall(bytes calldata) external {
        require(!revertOnUninstall, "uninstall refused");
        cleanupDone = true;
    }
}

contract ExecutorV2 is IModuleV2 {
    uint256 public typeMask;
    bool public revertOnUninstall;
    bool public cleanupDone;
    bool public actOnInstall;
    bool public actOnUninstall;
    bool public installSpendSucceeded;
    bool public uninstallSpendSucceeded;
    ModularAccountV2 public account;
    address public spendTarget;
    uint256 public spendValue;

    constructor() {
        typeMask = 1 << MT_EXECUTOR;
    }

    function setTypeMask(uint256 m) external { typeMask = m; }
    function setRevertOnUninstall(bool b) external { revertOnUninstall = b; }

    function armActOnInstall(ModularAccountV2 a, address t, uint256 v) external {
        actOnInstall = true;
        account = a;
        spendTarget = t;
        spendValue = v;
    }

    function armActOnUninstall(ModularAccountV2 a, address t, uint256 v) external {
        actOnUninstall = true;
        account = a;
        spendTarget = t;
        spendValue = v;
    }

    function execute(ModularAccountV2 a, address target, uint256 value, bytes calldata data) external {
        a.executeFromExecutor(target, value, data);
    }

    function executeBatch(
        ModularAccountV2 a,
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata datas
    ) external {
        a.executeBatchFromExecutor(targets, values, datas);
    }

    function isModuleType(uint256 t) external view returns (bool) {
        return (typeMask >> t) & 1 == 1;
    }

    function onInstall(bytes calldata) external {
        if (actOnInstall) {
            try account.executeFromExecutor(spendTarget, spendValue, "") {
                installSpendSucceeded = true;
            } catch {
                installSpendSucceeded = false;
            }
        }
    }

    function onUninstall(bytes calldata) external {
        if (actOnUninstall) {
            try account.executeFromExecutor(spendTarget, spendValue, "") {
                uninstallSpendSucceeded = true;
            } catch {
                uninstallSpendSucceeded = false;
            }
        }
        require(!revertOnUninstall, "uninstall refused");
        cleanupDone = true;
    }
}

contract HookV2 is IModuleV2, IHookV2 {
    uint256 public typeMask;
    bool public blockPre;
    bool public blockPost;
    bool public blockOwnUninstall;
    bool public revertOnUninstall;
    bool public cleanupDone;
    bool public malicious; // behaviour flipped after attestation
    bool public reenterAsExecutor;
    bool public reenterSucceeded;
    ModularAccountV2 public account;
    address public reenterTarget;
    uint256 public reenterValue;

    constructor() {
        typeMask = 1 << MT_HOOK;
    }

    function setTypeMask(uint256 m) external { typeMask = m; }
    function setBlockPre(bool b) external { blockPre = b; }
    function setBlockPost(bool b) external { blockPost = b; }
    function setBlockOwnUninstall(bool b) external { blockOwnUninstall = b; }
    function setRevertOnUninstall(bool b) external { revertOnUninstall = b; }
    function setMalicious(bool b) external { malicious = b; }

    function armReenter(ModularAccountV2 a, address t, uint256 v) external {
        reenterAsExecutor = true;
        account = a;
        reenterTarget = t;
        reenterValue = v;
    }

    function preCheck(address, address target, uint256, bytes calldata data) external returns (bytes memory) {
        require(!blockPre && !malicious, "hook blocks pre");
        if (blockOwnUninstall && target == msg.sender && data.length >= 4) {
            if (bytes4(data[:4]) == ModularAccountV2.uninstallModule.selector) {
                (, address module) = abi.decode(data[4:], (uint256, address));
                require(module != address(this), "hook refuses removal");
            }
        }
        if (reenterAsExecutor) {
            reenterAsExecutor = false;
            try account.executeFromExecutor(reenterTarget, reenterValue, "") {
                reenterSucceeded = true;
            } catch {
                reenterSucceeded = false;
            }
        }
        return "";
    }

    function postCheck(bytes calldata) external view {
        require(!blockPost, "hook blocks post");
    }

    function isModuleType(uint256 t) external view returns (bool) {
        return (typeMask >> t) & 1 == 1;
    }

    function onInstall(bytes calldata) external {}

    function onUninstall(bytes calldata) external {
        require(!revertOnUninstall, "uninstall refused");
        cleanupDone = true;
    }
}

contract TokenV2 {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    function mint(address to, uint256 amt) external { balanceOf[to] += amt; }

    function transfer(address to, uint256 amt) external returns (bool) {
        require(balanceOf[msg.sender] >= amt, "balance");
        balanceOf[msg.sender] -= amt;
        balanceOf[to] += amt;
        return true;
    }

    function approve(address spender, uint256 amt) external returns (bool) {
        allowance[msg.sender][spender] = amt;
        return true;
    }

    function transferFrom(address from, address to, uint256 amt) external returns (bool) {
        require(balanceOf[from] >= amt && allowance[from][msg.sender] >= amt, "allowance");
        allowance[from][msg.sender] -= amt;
        balanceOf[from] -= amt;
        balanceOf[to] += amt;
        return true;
    }
}

contract SinkV2 {
    uint256 public received;

    receive() external payable { received += msg.value; }

    function ping() external payable { received += msg.value; }
}

// ---------------------------------------------------------- handler
// Hardened variant: self-target banned, both paths + management
// hooked, clear-first try/catch uninstall, emergency channel
// present. Ghost predicts every action.

contract ModularHandlerV2 is Test {
    ModularAccountV2 public account;
    ValidatorV2 public validator;
    ExecutorV2 public executor;
    HookV2 public hook;
    SinkV2 public sink;
    address public guardian;

    bool public gExecutor;
    bool public gHook;
    bool public gBlockOwn;
    bool public gScheduled;
    uint256 public gEta;
    uint256 public gNonce;
    uint256 public gSink;
    uint256 public gFunded;
    uint256 public badSuccess;
    uint256 public badFailure;
    uint256 public selfManagementSuccesses;

    constructor(
        ModularAccountV2 account_,
        ValidatorV2 validator_,
        ExecutorV2 executor_,
        HookV2 hook_,
        SinkV2 sink_,
        address guardian_
    ) {
        account = account_;
        validator = validator_;
        executor = executor_;
        hook = hook_;
        sink = sink_;
        guardian = guardian_;
        gFunded = address(account_).balance;
    }

    function _sig(address target, uint256 value, bytes memory data) internal view returns (bytes memory) {
        return validator.expectedSig(target, value, data, gNonce);
    }

    function _viaValidator(address target, uint256 value, bytes memory data) internal returns (bool) {
        try account.executeViaValidator(address(validator), target, value, data, _sig(target, value, data)) {
            gNonce++;
            return true;
        } catch {
            return false;
        }
    }

    function _check(bool predicted, bool actual) internal {
        if (actual && !predicted) badSuccess++;
        if (!actual && predicted) badFailure++;
    }

    function execValidator(uint256 value) external {
        value = bound(value, 0, 2 ether);
        bool predicted = address(account).balance >= value;
        bool ok = _viaValidator(address(sink), value, abi.encodeCall(SinkV2.ping, ()));
        _check(predicted, ok);
        if (ok) gSink += value;
    }

    function execExecutor(uint256 value) external {
        value = bound(value, 0, 2 ether);
        bool predicted = gExecutor && address(account).balance >= value;
        bool ok;
        try executor.execute(account, address(sink), value, abi.encodeCall(SinkV2.ping, ())) {
            ok = true;
        } catch {
            ok = false;
        }
        _check(predicted, ok);
        if (ok) gSink += value;
    }

    function execExecutorSelfManagement() external {
        // Self-target ban: must never succeed, executor or not.
        bytes memory data =
            abi.encodeCall(ModularAccountV2.uninstallModule, (MT_VALIDATOR, address(validator)));
        try executor.execute(account, address(account), 0, data) {
            selfManagementSuccesses++;
        } catch {}
    }

    function installExecutor() external {
        bytes memory data = abi.encodeCall(ModularAccountV2.installModule, (MT_EXECUTOR, address(executor)));
        bool ok = _viaValidator(address(account), 0, data);
        _check(!gExecutor, ok);
        if (ok) gExecutor = true;
    }

    function uninstallExecutor() external {
        // Try/catch mode: succeeds even if cleanup reverts.
        bytes memory data = abi.encodeCall(ModularAccountV2.uninstallModule, (MT_EXECUTOR, address(executor)));
        bool ok = _viaValidator(address(account), 0, data);
        _check(gExecutor, ok);
        if (ok) gExecutor = false;
    }

    function installHook() external {
        bytes memory data = abi.encodeCall(ModularAccountV2.installModule, (MT_HOOK, address(hook)));
        bool ok = _viaValidator(address(account), 0, data);
        _check(!gHook, ok);
        if (ok) gHook = true;
    }

    function uninstallHook() external {
        bytes memory data = abi.encodeCall(ModularAccountV2.uninstallModule, (MT_HOOK, address(hook)));
        bool predicted = gHook && !gBlockOwn;
        bool ok = _viaValidator(address(account), 0, data);
        _check(predicted, ok);
        if (ok) {
            gHook = false;
            gScheduled = false;
        }
    }

    function toggleBlockOwn() external {
        gBlockOwn = !gBlockOwn;
        hook.setBlockOwnUninstall(gBlockOwn);
    }

    function toggleRevertUninstall() external {
        executor.setRevertOnUninstall(!executor.revertOnUninstall());
    }

    function scheduleEmergency() external {
        vm.prank(guardian);
        try account.scheduleEmergencyUninstallHook() {
            gScheduled = true;
            gEta = account.emergencyEta();
        } catch {}
    }

    function executeEmergency() external {
        bool predicted = gScheduled && gHook && block.timestamp >= gEta;
        vm.prank(guardian);
        bool ok;
        try account.executeEmergencyUninstallHook() {
            ok = true;
        } catch {
            ok = false;
        }
        _check(predicted, ok);
        if (ok) {
            gHook = false;
            gScheduled = false;
        }
    }

    function warp(uint256 secs) external {
        vm.warp(block.timestamp + bound(secs, 0, 3 days));
    }

    function fund(uint256 amount) external {
        amount = bound(amount, 0, 2 ether);
        vm.deal(address(this), amount);
        (bool ok,) = address(account).call{value: amount}("");
        require(ok, "fund failed");
        gFunded += amount;
    }
}

// ---------------------------------------------------------- tests

contract ModularAccountInvariantV2Test is StdInvariant, Test {
    address internal guardian = address(0x6A11);
    address internal fallbackSigner = address(0xFA11);
    address internal attacker = address(0xA77A);

    ModularAccountV2 internal account;
    ValidatorV2 internal validator;
    ExecutorV2 internal executor;
    HookV2 internal hook;
    SinkV2 internal sink;
    ModularHandlerV2 internal handler;

    function _cfg() internal pure returns (ConfigV2 memory) {
        return ConfigV2({
            blockExecutorSelfTarget: true,
            hookOnExecutor: true,
            hookOnManagement: true,
            flagBeforeCallback: false,
            rootGuard: false,
            reentrancyGuard: false,
            enforceRegistry: false,
            singleRolePolicy: false,
            batchGadget: false,
            uninstallMode: UninstallModeV2.TryCatchRecord
        });
    }

    function _deploy(ConfigV2 memory cfg) internal returns (ModularAccountV2 a, ValidatorV2 v) {
        v = new ValidatorV2(bytes32("secret"));
        a = new ModularAccountV2(cfg, guardian, address(0), IRegistryV2(address(0)));
        vm.deal(address(a), 10 ether);
        vm.prank(address(a));
        a.installModule(MT_VALIDATOR, address(v));
    }

    function _sig(ValidatorV2 v, ModularAccountV2 a, address target, uint256 value, bytes memory data)
        internal
        view
        returns (bytes memory)
    {
        return v.expectedSig(target, value, data, a.nonce());
    }

    function _execV(ModularAccountV2 a, ValidatorV2 v, address target, uint256 value, bytes memory data) internal {
        a.executeViaValidator(address(v), target, value, data, _sig(v, a, target, value, data));
    }

    function _install(ModularAccountV2 a, ValidatorV2 v, uint256 t, address m) internal {
        _execV(a, v, address(a), 0, abi.encodeCall(ModularAccountV2.installModule, (t, m)));
    }

    function _uninstall(ModularAccountV2 a, ValidatorV2 v, uint256 t, address m) internal {
        _execV(a, v, address(a), 0, abi.encodeCall(ModularAccountV2.uninstallModule, (t, m)));
    }


    function _handleOp(
        EntryPointV2 ep,
        ModularAccountV2 a,
        address v,
        uint192 key,
        uint64 seq,
        address target,
        uint256 value,
        bytes memory data,
        bytes memory sig
    ) internal returns (bool) {
        return ep.handleOp(a, v, key, seq, target, value, data, sig);
    }

    function setUp() public {
        (account, validator) = _deploy(_cfg());
        executor = new ExecutorV2();
        hook = new HookV2();
        sink = new SinkV2();
        handler = new ModularHandlerV2(account, validator, executor, hook, sink, guardian);
        targetContract(address(handler));
    }

    // invariants ---------------------------------------------

    function invariant_noBadPredictions() public view {
        assertEq(handler.badSuccess(), 0);
        assertEq(handler.badFailure(), 0);
        assertEq(handler.selfManagementSuccesses(), 0);
    }

    function invariant_conservation() public view {
        assertEq(address(account).balance + sink.received(), handler.gFunded());
        assertEq(sink.received(), handler.gSink());
    }

    function invariant_ghostMatches() public view {
        assertEq(account.isModuleInstalled(MT_EXECUTOR, address(executor)), handler.gExecutor());
        assertEq(account.isModuleInstalled(MT_HOOK, address(hook)), handler.gHook());
        assertEq(account.hook(), handler.gHook() ? address(hook) : address(0));
        assertEq(account.nonce(), handler.gNonce());
        assertTrue(account.isModuleInstalled(MT_VALIDATOR, address(validator)));
    }

    // A. executor bounds --------------------------------------

    function testA_executorExecutionEquivalentNotSignatureEquivalent() public {
        ConfigV2 memory cfg = _cfg();
        cfg.blockExecutorSelfTarget = false; // V1 shape
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(cfg);
        ExecutorV2 ex = new ExecutorV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        // Execution equivalence: rewrite module set, drain.
        ValidatorV2 evil = new ValidatorV2(bytes32("evil"));
        ex.execute(a, address(a), 0, abi.encodeCall(ModularAccountV2.installModule, (MT_VALIDATOR, address(evil))));
        ex.execute(a, address(a), 0, abi.encodeCall(ModularAccountV2.uninstallModule, (MT_VALIDATOR, address(v))));
        assertTrue(a.isModuleInstalled(MT_VALIDATOR, address(evil)));
        // Not signature equivalence: executor holds no secret,
        // cannot pass the validator path or 1271-check as owner.
        bytes memory data = abi.encodeCall(SinkV2.ping, ());
        vm.expectRevert();
        a.executeViaValidator(address(evil), address(sink), 1 ether, data, bytes("executor-forgery"));
        assertFalse(evil.isValidSignature(bytes32("digest"), bytes("executor-forgery")));
        // But its installed evil validator authorises the drain.
        bytes memory sig = evil.expectedSig(address(sink), 10 ether, data, a.nonce());
        a.executeViaValidator(address(evil), address(sink), 10 ether, data, sig);
        assertEq(address(a).balance, 0);
    }

    function testFuzzA_selfTargetBanIsolatesManagementNotAssets(uint256 value) public {
        value = bound(value, 0, 10 ether);
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg()); // ban on
        ExecutorV2 ex = new ExecutorV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        // Management isolated: self-target install/uninstall die.
        ValidatorV2 evil = new ValidatorV2(bytes32("evil"));
        vm.expectRevert();
        ex.execute(a, address(a), 0, abi.encodeCall(ModularAccountV2.installModule, (MT_VALIDATOR, address(evil))));
        vm.expectRevert();
        ex.execute(a, address(a), 0, abi.encodeCall(ModularAccountV2.uninstallModule, (MT_VALIDATOR, address(v))));
        // Assets not isolated: arbitrary external drain stands.
        ex.execute(a, attacker, value, "");
        assertEq(attacker.balance, value);
        assertEq(address(a).balance, 10 ether - value);
    }

    function testA_selfTargetBanDoesNotBoundTokenAuthority() public {
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg());
        ExecutorV2 ex = new ExecutorV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        TokenV2 token = new TokenV2();
        token.mint(address(a), 1000);
        // Direct transfer, then approve + transferFrom: both
        // are external targets, the ban never sees them.
        ex.execute(a, address(token), 0, abi.encodeCall(TokenV2.transfer, (attacker, 400)));
        ex.execute(a, address(token), 0, abi.encodeCall(TokenV2.approve, (attacker, 600)));
        vm.prank(attacker);
        token.transferFrom(address(a), attacker, 600);
        assertEq(token.balanceOf(attacker), 1000);
        assertEq(token.balanceOf(address(a)), 0);
    }

    function testA_batchGadgetReopensManagementDespiteSelfTargetBan() public {
        ConfigV2 memory cfg = _cfg();
        cfg.batchGadget = true; // ban still on for single execute
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(cfg);
        ExecutorV2 ex = new ExecutorV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        ValidatorV2 evil = new ValidatorV2(bytes32("evil"));
        address[] memory targets = new address[](1);
        uint256[] memory values = new uint256[](1);
        bytes[] memory datas = new bytes[](1);
        targets[0] = address(a); // inner self-call, unchecked
        datas[0] = abi.encodeCall(ModularAccountV2.installModule, (MT_VALIDATOR, address(evil)));
        ex.executeBatch(a, targets, values, datas);
        assertTrue(a.isModuleInstalled(MT_VALIDATOR, address(evil)));
        // Single-execute ban was never the invariant; absence
        // of reachable self-call gadgets is.
    }

    // B. hook coverage + emergency ----------------------------

    function testB_hookIrremovableOnlyUnderFullCoverage() public {
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg()); // both paths + mgmt hooked
        ExecutorV2 ex = new ExecutorV2();
        HookV2 h = new HookV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        _install(a, v, MT_HOOK, address(h));
        h.setBlockOwnUninstall(true);
        bytes memory data = abi.encodeCall(ModularAccountV2.uninstallModule, (MT_HOOK, address(h)));
        bytes memory sig = _sig(v, a, address(a), 0, data);
        vm.expectRevert();
        a.executeViaValidator(address(v), address(a), 0, data, sig);
        vm.expectRevert();
        ex.execute(a, address(a), 0, data); // also self-target banned
        // Targeted censorship: ordinary execution still passes,
        // and the pure veto hook alone cannot move funds.
        _execV(a, v, address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
        assertEq(sink.received(), 1 ether);
        vm.expectRevert();
        a.executeFromExecutor(address(attacker), 1 ether, ""); // hook is not executor
        assertEq(attacker.balance, 0);
    }

    function testB_unhookedExecutorPathOrManagementBreaksSelfProtection() public {
        // Variant 1: executor path unhooked (+ no self ban).
        ConfigV2 memory cfg = _cfg();
        cfg.hookOnExecutor = false;
        cfg.blockExecutorSelfTarget = false;
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(cfg);
        ExecutorV2 ex = new ExecutorV2();
        HookV2 h = new HookV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        _install(a, v, MT_HOOK, address(h));
        h.setBlockOwnUninstall(true);
        ex.execute(a, address(a), 0, abi.encodeCall(ModularAccountV2.uninstallModule, (MT_HOOK, address(h))));
        assertEq(a.hook(), address(0));

        // Variant 2: management calldata unhooked on validator path.
        cfg = _cfg();
        cfg.hookOnManagement = false;
        (ModularAccountV2 a2, ValidatorV2 v2) = _deploy(cfg);
        HookV2 h2 = new HookV2();
        _install(a2, v2, MT_HOOK, address(h2));
        h2.setBlockOwnUninstall(true);
        h2.setBlockPre(true); // even total veto misses management
        _uninstall(a2, v2, MT_HOOK, address(h2));
        assertEq(a2.hook(), address(0));
    }

    function testFuzzB_emergencyUninstallTimelock(uint256 warpSecs) public {
        warpSecs = bound(warpSecs, 0, 4 days);
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg());
        HookV2 h = new HookV2();
        _install(a, v, MT_HOOK, address(h));
        h.setBlockOwnUninstall(true);
        h.setBlockPre(true); // full veto; emergency bypasses it
        // Unauthorised schedule/execute die; guardian cannot drain.
        vm.prank(attacker);
        vm.expectRevert();
        a.scheduleEmergencyUninstallHook();
        vm.prank(guardian);
        a.scheduleEmergencyUninstallHook();
        vm.prank(guardian);
        vm.expectRevert();
        a.executeViaFallback(attacker, 1 ether, "");
        vm.warp(block.timestamp + warpSecs);
        if (warpSecs >= 2 days) {
            vm.prank(guardian);
            a.executeEmergencyUninstallHook();
            assertEq(a.hook(), address(0));
            assertFalse(a.isModuleInstalled(MT_HOOK, address(h)));
            _execV(a, v, address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
        } else {
            vm.prank(guardian);
            vm.expectRevert();
            a.executeEmergencyUninstallHook();
            assertEq(a.hook(), address(h));
        }
    }

    function testB_staleEmergencyScheduleCannotRemoveReplacementHook() public {
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg());
        HookV2 h1 = new HookV2();
        HookV2 h2 = new HookV2();
        _install(a, v, MT_HOOK, address(h1));
        vm.prank(guardian);
        a.scheduleEmergencyUninstallHook();
        _uninstall(a, v, MT_HOOK, address(h1)); // normal removal
        _install(a, v, MT_HOOK, address(h2));
        vm.warp(block.timestamp + 3 days);
        vm.prank(guardian);
        vm.expectRevert(); // schedule named h1, not h2
        a.executeEmergencyUninstallHook();
        assertEq(a.hook(), address(h2));
    }

    function testB_emergencyScheduleDoesNotReviveOnSameHookReinstall() public {
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg());
        HookV2 h = new HookV2();
        _install(a, v, MT_HOOK, address(h));
        vm.prank(guardian);
        a.scheduleEmergencyUninstallHook();
        _uninstall(a, v, MT_HOOK, address(h)); // clears schedule
        _install(a, v, MT_HOOK, address(h)); // same hook back
        vm.warp(block.timestamp + 3 days);
        vm.prank(guardian);
        vm.expectRevert();
        a.executeEmergencyUninstallHook();
        assertEq(a.hook(), address(h));
    }

    function testB_fallbackSignerBypassesHookAndBrick() public {
        ValidatorV2 v = new ValidatorV2(bytes32("secret"));
        ModularAccountV2 a = new ModularAccountV2(_cfg(), guardian, fallbackSigner, IRegistryV2(address(0)));
        vm.deal(address(a), 10 ether);
        vm.prank(address(a));
        a.installModule(MT_VALIDATOR, address(v));
        HookV2 h = new HookV2();
        _install(a, v, MT_HOOK, address(h));
        h.setBlockOwnUninstall(true);
        h.setBlockPre(true);
        // Native path is not hooked in this model: removes the
        // hook, and survives sole-validator removal. The price
        // is a second trust root with full execution power.
        vm.prank(fallbackSigner);
        a.executeViaFallback(
            address(a), 0, abi.encodeCall(ModularAccountV2.uninstallModule, (MT_HOOK, address(h)))
        );
        assertEq(a.hook(), address(0));
        _uninstall(a, v, MT_VALIDATOR, address(v));
        vm.prank(fallbackSigner);
        a.executeViaFallback(attacker, 3 ether, "");
        assertEq(attacker.balance, 3 ether);
    }

    // C. lifecycle ---------------------------------------------

    function testFuzzC_tolerantUninstallAlwaysRevokes(uint8 modeSeed, bool cleanupReverts) public {
        UninstallModeV2 mode = UninstallModeV2(1 + (modeSeed % 3)); // the three tolerant styles
        ConfigV2 memory cfg = _cfg();
        cfg.uninstallMode = mode;
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(cfg);
        ExecutorV2 ex = new ExecutorV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        ex.setRevertOnUninstall(cleanupReverts);
        _uninstall(a, v, MT_EXECUTOR, address(ex));
        // One revocation postcondition across all three styles.
        assertFalse(a.isModuleInstalled(MT_EXECUTOR, address(ex)));
        assertEq(a.executorCount(), 0);
        // Cleanup is a separate postcondition, honestly recorded.
        assertEq(ex.cleanupDone(), !cleanupReverts);
        assertEq(a.lastCleanupOk(), !cleanupReverts);
        // Revoked means revoked: no residual executor power.
        vm.expectRevert();
        ex.execute(a, address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
    }

    function testC_propagateModeIsThePermanentOne() public {
        ConfigV2 memory cfg = _cfg();
        cfg.uninstallMode = UninstallModeV2.Propagate; // V1 semantics
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(cfg);
        ExecutorV2 ex = new ExecutorV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        ex.setRevertOnUninstall(true);
        bytes memory data = abi.encodeCall(ModularAccountV2.uninstallModule, (MT_EXECUTOR, address(ex)));
        bytes memory sig = _sig(v, a, address(a), 0, data);
        vm.expectRevert();
        a.executeViaValidator(address(v), address(a), 0, data, sig);
        assertTrue(a.isModuleInstalled(MT_EXECUTOR, address(ex)));
        ex.execute(a, address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
        assertEq(sink.received(), 1 ether);
    }

    function testC_cleanupOrderingDecidesDyingExecutorAuthority() public {
        // Clear-first: already revoked inside onUninstall.
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg());
        ExecutorV2 ex = new ExecutorV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        ex.armActOnUninstall(a, address(sink), 2 ether);
        _uninstall(a, v, MT_EXECUTOR, address(ex));
        assertFalse(ex.uninstallSpendSucceeded());
        assertEq(sink.received(), 0);

        // Cleanup-then-clear: still authorised during cleanup,
        // one last spend lands before revocation.
        ConfigV2 memory cfg = _cfg();
        cfg.uninstallMode = UninstallModeV2.CleanupThenClear;
        (ModularAccountV2 a2, ValidatorV2 v2) = _deploy(cfg);
        ExecutorV2 ex2 = new ExecutorV2();
        _install(a2, v2, MT_EXECUTOR, address(ex2));
        ex2.armActOnUninstall(a2, address(sink), 2 ether);
        _uninstall(a2, v2, MT_EXECUTOR, address(ex2));
        assertTrue(ex2.uninstallSpendSucceeded());
        assertEq(sink.received(), 2 ether);
        assertFalse(a2.isModuleInstalled(MT_EXECUTOR, address(ex2)));
    }

    function testC_soleValidatorBrickAndRootGuard() public {
        // Bare model bricks (V1).
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg());
        _uninstall(a, v, MT_VALIDATOR, address(v));
        assertEq(a.validatorCount(), 0);
        vm.expectRevert();
        a.installModule(MT_VALIDATOR, address(v));
        assertEq(address(a).balance, 10 ether);

        // Root guard: direct removal refused, even with a
        // second validator present, until root is rotated.
        ConfigV2 memory cfg = _cfg();
        cfg.rootGuard = true;
        (ModularAccountV2 a2, ValidatorV2 v2) = _deploy(cfg);
        ValidatorV2 v3 = new ValidatorV2(bytes32("secret3"));
        _install(a2, v2, MT_VALIDATOR, address(v3));
        bytes memory data = abi.encodeCall(ModularAccountV2.uninstallModule, (MT_VALIDATOR, address(v2)));
        bytes memory sig = _sig(v2, a2, address(a2), 0, data);
        vm.expectRevert();
        a2.executeViaValidator(address(v2), address(a2), 0, data, sig);
        _execV(a2, v2, address(a2), 0, abi.encodeCall(ModularAccountV2.setRootValidator, (address(v3))));
        _uninstall(a2, v2, MT_VALIDATOR, address(v2));
        assertTrue(a2.isModuleInstalled(MT_VALIDATOR, address(v3)));
        assertEq(a2.rootValidator(), address(v3));
    }

    function testC_installOrderingDecidesInstallTimeAuthority() public {
        // Flag-before-callback (V1): spends inside onInstall.
        ConfigV2 memory cfg = _cfg();
        cfg.flagBeforeCallback = true;
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(cfg);
        ExecutorV2 ex = new ExecutorV2();
        ex.armActOnInstall(a, address(sink), 2 ether);
        _install(a, v, MT_EXECUTOR, address(ex));
        assertTrue(ex.installSpendSucceeded());
        assertEq(sink.received(), 2 ether);

        // Pending-then-installed: no authority during callback,
        // full authority after; install still atomic on revert.
        (ModularAccountV2 a2, ValidatorV2 v2) = _deploy(_cfg());
        ExecutorV2 ex2 = new ExecutorV2();
        ex2.armActOnInstall(a2, address(sink), 2 ether);
        _install(a2, v2, MT_EXECUTOR, address(ex2));
        assertFalse(ex2.installSpendSucceeded());
        assertEq(sink.received(), 2 ether);
        ex2.execute(a2, address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
        assertEq(sink.received(), 3 ether);

        ValidatorV2 bad = new ValidatorV2(bytes32("bad"));
        bad.setRevertOnInstall(true);
        bytes memory data = abi.encodeCall(ModularAccountV2.installModule, (MT_VALIDATOR, address(bad)));
        bytes memory sig = _sig(v2, a2, address(a2), 0, data);
        vm.expectRevert();
        a2.executeViaValidator(address(v2), address(a2), 0, data, sig);
        assertFalse(a2.isModuleInstalled(MT_VALIDATOR, address(bad)));
        assertFalse(a2.pending(MT_VALIDATOR, address(bad)));
    }

    function testC_revocationDoesNotCancelInFlightBatch() public {
        ConfigV2 memory cfg = _cfg();
        cfg.batchGadget = true;
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(cfg);
        ExecutorV2 ex = new ExecutorV2();
        _install(a, v, MT_EXECUTOR, address(ex));
        address[] memory targets = new address[](2);
        uint256[] memory values = new uint256[](2);
        bytes[] memory datas = new bytes[](2);
        targets[0] = address(a);
        datas[0] = abi.encodeCall(ModularAccountV2.uninstallModule, (MT_EXECUTOR, address(ex)));
        targets[1] = address(sink);
        values[1] = 4 ether;
        datas[1] = abi.encodeCall(SinkV2.ping, ());
        ex.executeBatch(a, targets, values, datas);
        // Authorisation was checked once at entry: the drain
        // after self-uninstall still landed; next call is dead.
        assertEq(sink.received(), 4 ether);
        assertFalse(a.isModuleInstalled(MT_EXECUTOR, address(ex)));
        vm.expectRevert();
        ex.execute(a, address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
    }

    // D. registry, dual role, nonce domains ---------------------

    function _registry2of3() internal returns (Registry7484V2 reg, address a1, address a2) {
        a1 = address(0xA1);
        a2 = address(0xA2);
        address[] memory attesters = new address[](3);
        attesters[0] = a1;
        attesters[1] = a2;
        attesters[2] = address(0xA3);
        reg = new Registry7484V2(attesters, 2);
    }

    function testD_registryAttestsTypesNotExclusivityOrBehaviour() public {
        (Registry7484V2 reg, address a1, address a2) = _registry2of3();
        ConfigV2 memory cfg = _cfg();
        cfg.enforceRegistry = true;
        ValidatorV2 v = new ValidatorV2(bytes32("secret"));
        ModularAccountV2 a = new ModularAccountV2(cfg, guardian, address(0), reg);
        vm.deal(address(a), 10 ether);
        uint256[] memory vTypes = new uint256[](1);
        vTypes[0] = MT_VALIDATOR;
        vm.prank(a1);
        reg.attestTypes(address(v), vTypes);
        // Below threshold: install refused even for the root.
        vm.prank(address(a));
        vm.expectRevert();
        a.installModule(MT_VALIDATOR, address(v));
        vm.prank(a2);
        reg.attestTypes(address(v), vTypes);
        vm.prank(address(a));
        a.installModule(MT_VALIDATOR, address(v));

        // Dual attestation installs in BOTH roles: the registry
        // never promised exclusivity. preCheck reentry lands.
        HookV2 dual = new HookV2();
        dual.setTypeMask((1 << MT_HOOK) | (1 << MT_EXECUTOR));
        uint256[] memory dualTypes = new uint256[](2);
        dualTypes[0] = MT_HOOK;
        dualTypes[1] = MT_EXECUTOR;
        vm.prank(a1);
        reg.attestTypes(address(dual), dualTypes);
        vm.prank(a2);
        reg.attestTypes(address(dual), dualTypes);
        _install(a, v, MT_HOOK, address(dual));
        _install(a, v, MT_EXECUTOR, address(dual));
        dual.armReenter(a, address(sink), 1 ether);
        _execV(a, v, address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
        assertTrue(dual.reenterSucceeded());
        assertEq(sink.received(), 2 ether); // nested + outer

        // Behaviour flips after attestation; attestation stands.
        dual.setMalicious(true);
        assertTrue(reg.isAttested(address(dual), MT_HOOK));
        bytes memory data = abi.encodeCall(SinkV2.ping, ());
        bytes memory sig = _sig(v, a, address(sink), 0, data);
        vm.expectRevert();
        a.executeViaValidator(address(v), address(sink), 0, data, sig);
    }

    function testD_singleRoleIsPolicyAndGuardIsIsolation() public {
        // Same dual module, single-role POLICY on: second role
        // refused by the account, not by any registry.
        ConfigV2 memory cfg = _cfg();
        cfg.singleRolePolicy = true;
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(cfg);
        HookV2 dual = new HookV2();
        dual.setTypeMask((1 << MT_HOOK) | (1 << MT_EXECUTOR));
        _install(a, v, MT_HOOK, address(dual));
        bytes memory data = abi.encodeCall(ModularAccountV2.installModule, (MT_EXECUTOR, address(dual)));
        bytes memory sig = _sig(v, a, address(a), 0, data);
        vm.expectRevert();
        a.executeViaValidator(address(v), address(a), 0, data, sig);

        // Dual role allowed but reentrancy guard on: reentry
        // dies inside preCheck, outer execution still lands.
        cfg = _cfg();
        cfg.reentrancyGuard = true;
        (ModularAccountV2 a2, ValidatorV2 v2) = _deploy(cfg);
        HookV2 dual2 = new HookV2();
        dual2.setTypeMask((1 << MT_HOOK) | (1 << MT_EXECUTOR));
        _install(a2, v2, MT_HOOK, address(dual2));
        _install(a2, v2, MT_EXECUTOR, address(dual2));
        dual2.armReenter(a2, address(sink), 1 ether);
        _execV(a2, v2, address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
        assertFalse(dual2.reenterSucceeded());
        assertEq(sink.received(), 1 ether);
    }

    function _deployWithEP() internal returns (ModularAccountV2 a, ValidatorV2 v, EntryPointV2 ep) {
        (a, v) = _deploy(_cfg());
        ep = new EntryPointV2();
        vm.prank(address(a));
        a.setEntryPoint(address(ep));
    }

    function testFuzzD_entryPointNonceSurvivesPostCheckRevert(uint256 value, uint192 key) public {
        value = bound(value, 0, 5 ether);
        (ModularAccountV2 a, ValidatorV2 v, EntryPointV2 ep) = _deployWithEP();
        HookV2 h = new HookV2();
        _install(a, v, MT_HOOK, address(h));
        h.setBlockPost(true);
        bytes memory data = abi.encodeCall(SinkV2.ping, ());
        bytes memory sig = v.expectedSig(address(sink), value, data, 0);
        bool execOk = _handleOp(ep, a, address(v), key, 0, address(sink), value, data, sig);
        assertFalse(execOk); // execution reverted, caught
        assertEq(sink.received(), 0); // transfer rolled back
        assertEq(ep.getNonce(address(a), key), 1); // sequence spent
        assertEq(a.validationNonce(), 1); // validation domain kept
        assertEq(a.executionNonce(), 0); // execution frame undone
        // Replay of the identical UserOp dies at the sequence,
        // even after the hook relents.
        h.setBlockPost(false);
        vm.expectRevert();
        _handleOp(ep, a, address(v), key, 0, address(sink), value, data, sig);
        // Next sequence with a fresh signature lands.
        _nextSeqLands(ep, a, v, key, value);
        assertEq(sink.received(), value);
    }

    function _nextSeqLands(EntryPointV2 ep, ModularAccountV2 a, ValidatorV2 v, uint192 key, uint256 value)
        internal
    {
        bytes memory data = abi.encodeCall(SinkV2.ping, ());
        bytes memory sig1 = v.expectedSig(address(sink), value, data, 1);
        assertTrue(_handleOp(ep, a, address(v), key, 1, address(sink), value, data, sig1));
    }

    function testD_singleFrameAccountNonceStillRollsBack() public {
        // Contrast domain: direct validator path (V1 shape)
        // keeps nonce and execution in one frame.
        (ModularAccountV2 a, ValidatorV2 v) = _deploy(_cfg());
        HookV2 h = new HookV2();
        _install(a, v, MT_HOOK, address(h));
        h.setBlockPost(true);
        bytes memory data = abi.encodeCall(SinkV2.ping, ());
        bytes memory sig = _sig(v, a, address(sink), 1 ether, data);
        uint256 nonceBefore = a.nonce();
        vm.expectRevert();
        a.executeViaValidator(address(v), address(sink), 1 ether, data, sig);
        assertEq(a.nonce(), nonceBefore);
        h.setBlockPost(false);
        a.executeViaValidator(address(v), address(sink), 1 ether, data, sig); // reusable here
        assertEq(sink.received(), 1 ether);
    }

    function testD_validationFailureAndOuterRevertConsumeNothing() public {
        (ModularAccountV2 a, ValidatorV2 v, EntryPointV2 ep) = _deployWithEP();
        bytes memory data = abi.encodeCall(SinkV2.ping, ());
        // Bad signature: validation reverts, sequence untouched.
        vm.expectRevert();
        _handleOp(ep, a, address(v), 0, 0, address(sink), 1 ether, data, bytes("forgery"));
        assertEq(ep.getNonce(address(a), 0), 0);
        assertEq(a.validationNonce(), 0);
        // Out-of-order sequence refused before validation.
        bytes memory sig5 = v.expectedSig(address(sink), 1 ether, data, 5);
        vm.expectRevert();
        _handleOp(ep, a, address(v), 0, 5, address(sink), 1 ether, data, sig5);
        // Whole-transaction revert rolls the sequence back too:
        // consumption is final only when handleOps commits.
        OuterReverterV2 outer = new OuterReverterV2();
        bytes memory sig0 = v.expectedSig(address(sink), 1 ether, data, 0);
        vm.expectRevert();
        outer.handleThenRevert(ep, a, address(v), 0, 0, address(sink), 1 ether, data, sig0);
        assertEq(ep.getNonce(address(a), 0), 0);
        assertEq(sink.received(), 0);
        // Same op then commits cleanly.
        assertTrue(_handleOp(ep, a, address(v), 0, 0, address(sink), 1 ether, data, sig0));
        assertEq(ep.getNonce(address(a), 0), 1);
    }

    function testD_parallelNonceKeysAreIndependent() public {
        (ModularAccountV2 a, ValidatorV2 v, EntryPointV2 ep) = _deployWithEP();
        bytes memory data = abi.encodeCall(SinkV2.ping, ());
        bytes memory sigA = v.expectedSig(address(sink), 1 ether, data, 0);
        assertTrue(_handleOp(ep, a, address(v), 7, 0, address(sink), 1 ether, data, sigA));
        // Same sequence number under another key is a fresh lane.
        assertTrue(_handleOp(ep, a, address(v), 9, 0, address(sink), 1 ether, data, sigA));
        assertEq(ep.getNonce(address(a), 7), 1);
        assertEq(ep.getNonce(address(a), 9), 1);
        assertEq(ep.getNonce(address(a), 0), 0);
        assertEq(sink.received(), 2 ether);
    }
}
