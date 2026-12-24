// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// EIP-7702 EOA-delegation fixture V2, one file, all mocks injected.
// V1 pinned the bare model (anyone submits, invalid tuples skip,
// chainId 0 wildcard, clearing removes code not storage, signed
// batches resurrect). V2 answers four adversarial-review questions, each
// bound re-verified locally against the EIP-7702 specification
// before being pinned; corrections are marked as such:
//   A. Historical-signature revival bound HOLDS. With execNonce at
//      n0 and stock signature nonce set S (distinct, otherwise
//      valid), successful batches <= min(|S|, max(S)-n0+1); the
//      bound is tight only for a consecutive run from n0, a gap
//      strands everything above it, same-nonce signatures are
//      mutually exclusive. Authorization-nonce advancement does
//      not advance execNonce. Session grants revive whole (one
//      grant, unbounded calls up to its per-call cap/expiry);
//      permit never died -- the token's nonce space is untouched
//      by delegation state. Epoch binding closes the hole ONLY
//      if every verifier checks it AND the epoch is actually
//      bumped while delegated: clearing via authorization runs
//      no implementation hook, so clear-then-redelegate to the
//      same implementation reads the old epoch and old signatures
//      revive. That is the first false point.
//   B. Same-transaction initialize does NOT fully close the
//      window. The authorization list is processed before
//      execution and is NOT rolled back if execution reverts:
//      authorization applied + initialize reverted = delegated
//      and uninitialized, race still open. Authorization tuples
//      are bearer instruments: whoever lands the tuple first
//      burns the nonce, and the loser's tuple is skipped while
//      their transaction body still executes -- authorization
//      winner and initialization winner are different invariants.
//      The fix pinned here is initialize parameters signed by the
//      EOA key. Immutable owner removes the window but welds the
//      owner into shared bytecode: two EOAs delegating to one
//      implementation share one control principal; storage
//      isolation is not control isolation, and neither EOA key
//      can execute.
//   C. Wildcard (chainId 0) replay HOLDS; permissionless nonce
//      padding does NOT. A third party cannot move the account
//      nonce by transfers or forged tuples: without the key, an
//      authorization, or a nonce-advancing delegated execution
//      path, alignment cost is unbounded. Correction/hedge made
//      concrete: delegated code that anyone can drive into
//      CREATE does advance the account nonce (protocol effect),
//      which both pads alignment and griefs pending tuples.
//      Fresh accounts sit at nonce 0 on every chain, so alignment
//      there is deterministic, not probabilistic. One wildcard
//      tuple covers k compatible chains instead of 1; a wildcard
//      clear replayed elsewhere kills that chain's delegation
//      (at most k-1 extra chains, duration unbounded until a
//      fresh authorization lands), a chain-bound clear does not
//      travel.
//   D. Production semantics that kill V1 assertions, in order:
//      (1) Authorization nonce and sender nonce are the SAME
//      account nonce, and the sender nonce increments BEFORE
//      the list is processed: a self-submitted tuple must carry
//      txNonce+1 (signing txNonce is skipped), success leaves
//      txNonce+2. Sponsor-submitted tuples carry the current
//      nonce. Multiple self tuples must be consecutive.
//      (2) Delegation resolves ONE hop. Delegating to an account
//      that itself carries a designator (including self) does
//      not loop as V1 modelled: the designator bytes execute,
//      0xef is an invalid opcode, exceptional halt, all forwarded
//      gas consumed. Clearing still works (protocol-level).
//      (3) EXTCODESIZE returns 23 and EXTCODEHASH returns
//      keccak256(designator), never the implementation code
//      hash, while the account can still originate transactions:
//      downstream isContract / codehash-identity checks
//      misclassify in both directions.
//      (4) Gas and validity accounting: intrinsic precharge is
//      PER_EMPTY_ACCOUNT_COST (25000) per tuple regardless of
//      validity or duplication; the refund counter gains
//      PER_EMPTY_ACCOUNT_COST - PER_AUTH_BASE_COST (12500) only
//      for an APPLIED tuple whose authority was non-empty
//      (refund step sits after the chain/nonce/code checks, so
//      skipped tuples earn nothing -- a duplicated valid tuple
//      pair precharges 50000 and refunds 12500 once), and the
//      actual refund is capped at 20% of gas used. Encoding
//      bounds (nonce >= 2**64, y_parity >= 2**8, empty list)
//      invalidate the WHOLE transaction; processing failures
//      (wrong chain, nonce >= 2**64-1, high-s, y_parity > 1,
//      authority code non-empty and not a designator, nonce
//      mismatch) skip only that tuple.
// @dev Model notes: authorization digest is a model hash over
//      (0x05, chain_id, address, nonce) with no account binding,
//      as in production (keccak256(0x05 || rlp([chain_id,
//      address, nonce]))); the authority is the recovered signer.
//      Protocol state lives in unstructured slots
//      so implementation layouts see fresh EOA storage. CREATE's
//      nonce increment is written to the nonce slot explicitly
//      where the protocol would do it automatically.

uint256 constant SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141;
uint256 constant SECP256K1_N_HALF = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0;
uint256 constant PER_AUTH_BASE_COST = 12500;
uint256 constant PER_EMPTY_ACCOUNT_COST = 25000;

interface IEoaIdentityV2 {
    function eoaOwner() external view returns (address);
}

contract SinkV2 {
    uint256 public pings;

    function ping() external payable {
        pings++;
    }

    receive() external payable {}
}

// Batch executor with an epoch. Layout in the EOA:
// slot 0 owner, slot 1 execNonce, slot 2 initialized, slot 3 epoch.
contract BatchExecutorV2 {
    struct Call {
        address to;
        uint256 value;
        bytes data;
    }

    address public owner;
    uint256 public execNonce;
    bool public initialized;
    uint256 public epoch;

    error AlreadyInitialized();
    error ZeroOwner();
    error NotOwner();
    error BadSignature();
    error BadEpoch();
    error CallFailed(uint256 index);

    function initialize(address newOwner) external {
        if (initialized) revert AlreadyInitialized();
        if (newOwner == address(0)) revert ZeroOwner();
        initialized = true;
        owner = newOwner;
    }

    // B-fix: initialization parameters authorized by the EOA key
    // itself, so a front-runner cannot substitute their address
    // and a sponsor can land it atomically without a race.
    function initializeWithSig(address newOwner, uint8 v, bytes32 r, bytes32 s) external {
        if (initialized) revert AlreadyInitialized();
        if (newOwner == address(0)) revert ZeroOwner();
        address signer = IEoaIdentityV2(address(this)).eoaOwner();
        if (ecrecover(initDigestFor(address(this), newOwner), v, r, s) != signer) revert BadSignature();
        initialized = true;
        owner = newOwner;
    }

    function initDigestFor(address account, address newOwner) public pure returns (bytes32) {
        return keccak256(abi.encode("eip7702v2.init", account, newOwner));
    }

    function ownerExecute(Call[] calldata calls) external {
        if (msg.sender != owner) revert NotOwner();
        _execute(calls);
    }

    // Epoch bump is an explicit act while delegated; the protocol
    // clear path cannot do this (no hook runs).
    function bumpEpoch() external {
        if (msg.sender != owner && msg.sender != address(this)) revert NotOwner();
        epoch++;
    }

    function digestFor(address account, Call[] calldata calls, uint256 nonce) public pure returns (bytes32) {
        bytes32 h = keccak256(abi.encode(account, nonce, calls.length));
        for (uint256 i = 0; i < calls.length; i++) {
            h = keccak256(abi.encode(h, calls[i].to, calls[i].value, keccak256(calls[i].data)));
        }
        return h;
    }

    function digestForEpoch(address account, Call[] calldata calls, uint256 nonce, uint256 epoch_)
        public
        pure
        returns (bytes32)
    {
        return keccak256(abi.encode("eip7702v2.epoch", digestFor(account, calls, nonce), epoch_));
    }

    // Legacy verifier: no epoch. Survives any epoch bump.
    function executeWithSig(Call[] calldata calls, uint256 nonce, uint8 v, bytes32 r, bytes32 s) external {
        if (nonce != execNonce) revert BadSignature();
        address signer = IEoaIdentityV2(address(this)).eoaOwner();
        if (ecrecover(digestFor(address(this), calls, nonce), v, r, s) != signer) revert BadSignature();
        execNonce = nonce + 1;
        _execute(calls);
    }

    function executeWithSigEpoch(
        Call[] calldata calls,
        uint256 nonce,
        uint256 epoch_,
        uint8 v,
        bytes32 r,
        bytes32 s
    ) external {
        if (epoch_ != epoch) revert BadEpoch();
        if (nonce != execNonce) revert BadSignature();
        address signer = IEoaIdentityV2(address(this)).eoaOwner();
        if (ecrecover(digestForEpoch(address(this), calls, nonce, epoch_), v, r, s) != signer) {
            revert BadSignature();
        }
        execNonce = nonce + 1;
        _execute(calls);
    }

    function _execute(Call[] calldata calls) internal {
        for (uint256 i = 0; i < calls.length; i++) {
            (bool ok,) = calls[i].to.call{value: calls[i].value}(calls[i].data);
            if (!ok) revert CallFailed(i);
        }
    }

    receive() external payable {}
}

// B: immutable owner welded into shared bytecode.
contract ImmutableOwnerImplV2 {
    struct Call {
        address to;
        uint256 value;
        bytes data;
    }

    address public immutable owner;

    constructor(address owner_) {
        owner = owner_;
    }

    error NotOwner();
    error CallFailed(uint256 index);

    function ownerExecute(Call[] calldata calls) external {
        if (msg.sender != owner) revert NotOwner();
        for (uint256 i = 0; i < calls.length; i++) {
            (bool ok,) = calls[i].to.call{value: calls[i].value}(calls[i].data);
            if (!ok) revert CallFailed(i);
        }
    }

    receive() external payable {}
}

// A: session grant. Layout: slot 0 sessionKey, slot 1 per-call
// cap, slot 2 expiry, slot 3 sessionInit. No total-spend cap:
// one grant authorizes unbounded calls until expiry.
contract SessionImplV2 {
    address public sessionKey;
    uint256 public spendCap;
    uint256 public expiry;
    bool public sessionInit;

    error AlreadyInitialized();
    error NotSession();
    error OverCap();
    error Expired();

    function initializeSession(address key, uint256 cap, uint256 expiry_) external {
        if (sessionInit) revert AlreadyInitialized();
        sessionInit = true;
        sessionKey = key;
        spendCap = cap;
        expiry = expiry_;
    }

    function sessionSpend(address to, uint256 value) external {
        if (msg.sender != sessionKey) revert NotSession();
        if (block.timestamp > expiry) revert Expired();
        if (value > spendCap) revert OverCap();
        (bool ok,) = to.call{value: value}("");
        require(ok, "spend failed");
    }

    receive() external payable {}
}

// A: minimal permit token. Permit nonce space lives in the token;
// delegation state of the owner account is never consulted.
contract PermitTokenV2 {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    mapping(address => uint256) public nonces;

    error BadSignature();
    error Expired();
    error Insufficient();

    constructor(address holder, uint256 amount) {
        balanceOf[holder] = amount;
    }

    function permitDigest(address owner_, address spender, uint256 value, uint256 nonce, uint256 deadline)
        public
        view
        returns (bytes32)
    {
        return keccak256(abi.encode("eip7702v2.permit", address(this), owner_, spender, value, nonce, deadline));
    }

    function permit(address owner_, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s)
        external
    {
        if (block.timestamp > deadline) revert Expired();
        if (ecrecover(permitDigest(owner_, spender, value, nonces[owner_], deadline), v, r, s) != owner_) {
            revert BadSignature();
        }
        nonces[owner_]++;
        allowance[owner_][spender] = value;
    }

    function transferFrom(address from, address to, uint256 value) external {
        if (allowance[from][msg.sender] < value || balanceOf[from] < value) revert Insufficient();
        allowance[from][msg.sender] -= value;
        balanceOf[from] -= value;
        balanceOf[to] += value;
    }
}

// C-hedge: delegated code anyone can drive into CREATE advances
// the account nonce. The protocol increments the creator nonce
// automatically; the model writes its nonce slot explicitly.
contract CreateBumperV2 {
    bytes32 internal constant SLOT_NONCE = keccak256("eip7702v2.model.nonce");

    function spawn() external returns (address) {
        SinkV2 child = new SinkV2();
        bytes32 slot = SLOT_NONCE;
        assembly {
            sstore(slot, add(sload(slot), 1))
        }
        return address(child);
    }

    receive() external payable {}
}

// D3: downstream code-identity classifier reading the designator.
contract CodeClassifierV2 {
    function classify(Eoa7702V2 account)
        external
        view
        returns (uint256 size, bytes32 codeHash, bool isContract)
    {
        size = account.__extcodesize();
        codeHash = account.__extcodehash();
        isContract = size > 0;
    }

    // ERC-721/1155-style gate: hook called iff code present.
    function wouldCallReceiverHook(Eoa7702V2 account) external view returns (bool) {
        return account.__extcodesize() > 0;
    }
}

contract Eoa7702V2 {
    struct Auth {
        uint256 chainId;
        address implementation;
        uint256 nonce;
        uint256 yParity;
        bytes32 r;
        uint256 s;
    }

    bytes32 internal constant SLOT_DELEGATE = keccak256("eip7702v2.model.delegate");
    bytes32 internal constant SLOT_NONCE = keccak256("eip7702v2.model.nonce");
    bytes32 internal constant SLOT_CHAIN = keccak256("eip7702v2.model.chain");
    bytes32 internal constant SLOT_EXISTS = keccak256("eip7702v2.model.exists");
    bytes32 internal constant SLOT_HAS_CODE = keccak256("eip7702v2.model.hasCode");

    address public immutable eoaOwner;

    error TxInvalid();
    error BadTxNonce();

    constructor(address owner_, bool exists_) {
        eoaOwner = owner_;
        _set(SLOT_CHAIN, 1);
        _set(SLOT_EXISTS, exists_ ? 1 : 0);
    }

    function _get(bytes32 slot) internal view returns (uint256 v) {
        assembly {
            v := sload(slot)
        }
    }

    function _set(bytes32 slot, uint256 v) internal {
        assembly {
            sstore(slot, v)
        }
    }

    function __delegate() public view returns (address) {
        return address(uint160(_get(SLOT_DELEGATE)));
    }

    function __nonce() public view returns (uint256) {
        return _get(SLOT_NONCE);
    }

    function __chainId() public view returns (uint256) {
        return _get(SLOT_CHAIN);
    }

    function __setChainId(uint256 c) public {
        _set(SLOT_CHAIN, c);
    }

    // Test knob: authority carries ordinary contract code (not a
    // designator), so every tuple for it is skipped.
    function __setHasContractCode(bool b) public {
        _set(SLOT_HAS_CODE, b ? 1 : 0);
    }

    function __isEmpty() public view returns (bool) {
        return _get(SLOT_EXISTS) == 0 && address(this).balance == 0 && __nonce() == 0 && __delegate() == address(0);
    }

    function __designator() public view returns (bytes memory) {
        address d = __delegate();
        if (d == address(0)) return "";
        return abi.encodePacked(hex"ef0100", d);
    }

    // D3: code-reading opcodes see the designator, never the
    // implementation.
    function __extcodesize() public view returns (uint256) {
        return __delegate() == address(0) ? 0 : 23;
    }

    function __extcodehash() public view returns (bytes32) {
        if (__delegate() == address(0)) return keccak256("");
        return keccak256(__designator());
    }

    // Production digest binds no account address: the authority
    // is whoever the signature recovers to, which is exactly why
    // a tuple replays wherever that account's nonce aligns.
    function authDigest(uint256 chainId, address implementation, uint256 nonce) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(bytes1(0x05), chainId, implementation, nonce));
    }

    function intrinsicAuthCost(uint256 tupleCount) public pure returns (uint256) {
        return PER_EMPTY_ACCOUNT_COST * tupleCount;
    }

    // EIP-3529: actual refund capped at 20% of gas used.
    function actualRefund(uint256 refundCounter, uint256 gasUsed) public pure returns (uint256) {
        uint256 cap = gasUsed / 5;
        return refundCounter < cap ? refundCounter : cap;
    }

    // D1/D3: originating a plain transaction is never blocked by
    // delegation; it consumes the same account nonce.
    function __sendTx(uint256 txNonce) external {
        if (txNonce != __nonce()) revert BadTxNonce();
        _set(SLOT_NONCE, txNonce + 1);
    }

    // Set-code transaction processing, spec order:
    //   encoding bounds -> whole tx invalid (revert, nothing applied)
    //   sender nonce increment (self-submitted only here; a
    //     sponsor's own nonce lives on the sponsor's account)
    //   per tuple, in order, failures skip the tuple:
    //     chain id, nonce < 2**64-1, low-s + y_parity <= 1 +
    //     signature recovery, authority code empty-or-designator,
    //     authority nonce match; then refund step, set code,
    //     authority nonce++
    //   execution leg; its revert does NOT roll back the list.
    function __processSetCodeTx(
        bool senderIsSelf,
        uint256 txNonce,
        Auth[] calldata list,
        address execTarget,
        bytes calldata execData
    ) external returns (uint256 applied, uint256 refundCounter, bool execOk) {
        if (list.length == 0) revert TxInvalid();
        for (uint256 i = 0; i < list.length; i++) {
            if (list[i].nonce >= 2 ** 64) revert TxInvalid();
            if (list[i].yParity >= 2 ** 8) revert TxInvalid();
        }
        if (senderIsSelf) {
            if (txNonce != __nonce()) revert BadTxNonce();
            _set(SLOT_NONCE, txNonce + 1);
        }
        for (uint256 i = 0; i < list.length; i++) {
            (bool ok, uint256 refund) = _applyOne(list[i]);
            if (ok) applied++;
            refundCounter += refund;
        }
        if (execTarget == address(0)) {
            execOk = true;
        } else {
            (execOk,) = execTarget.call(execData);
        }
    }

    // No ordinary storage variables in this contract: slot 0..
    // belong to the implementation layout in the EOA.
    function _applyOne(Auth calldata a) internal returns (bool applied, uint256 refund) {
        if (a.chainId != 0 && a.chainId != __chainId()) return (false, 0);
        if (a.nonce >= 2 ** 64 - 1) return (false, 0);
        if (a.yParity > 1) return (false, 0);
        if (a.s > SECP256K1_N_HALF) return (false, 0);
        address recovered = ecrecover(
            authDigest(a.chainId, a.implementation, a.nonce), uint8(27 + a.yParity), a.r, bytes32(a.s)
        );
        if (recovered != eoaOwner) return (false, 0);
        if (_get(SLOT_HAS_CODE) != 0) return (false, 0);
        if (a.nonce != __nonce()) return (false, 0);
        if (!__isEmpty()) refund = PER_EMPTY_ACCOUNT_COST - PER_AUTH_BASE_COST;
        _set(SLOT_DELEGATE, uint256(uint160(a.implementation)));
        _set(SLOT_NONCE, a.nonce + 1);
        return (true, refund);
    }

    // Single-hop resolution: if the delegation target itself
    // carries a designator, the designator bytes are the code
    // and 0xef halts exceptionally, consuming all forwarded gas.
    function _targetHasDesignator(address d) internal view returns (bool) {
        if (d == address(this)) return true;
        (bool ok, bytes memory ret) = d.staticcall(abi.encodeWithSignature("__delegate()"));
        return ok && ret.length == 32 && abi.decode(ret, (address)) != address(0);
    }

    fallback() external payable {
        address d = __delegate();
        require(d != address(0), "no code");
        if (_targetHasDesignator(d)) {
            assembly {
                invalid()
            }
        }
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), d, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    receive() external payable {
        address d = __delegate();
        if (d == address(0)) return;
        if (_targetHasDesignator(d)) {
            assembly {
                invalid()
            }
        }
        assembly {
            let ok := delegatecall(gas(), d, 0, 0, 0, 0)
            if iszero(ok) { revert(0, 0) }
        }
    }
}

contract Eip7702V2Handler is Test {
    Eoa7702V2 public eoa;
    BatchExecutorV2 public batch;
    ImmutableOwnerImplV2 public immutableImpl;
    CreateBumperV2 public bumper;
    SinkV2 public sink;
    uint256 public eoaPk;
    address public alice;
    address public bob;

    address public gDelegate;
    uint256 public gNonce;
    uint256 public gChainId;
    bool public gInitialized;
    address public gOwner;
    uint256 public gExecNonce;
    uint256 public gEpoch;
    uint256 public totalFunded;
    uint256 public badSuccess;
    uint256 public badFailure;

    constructor(
        Eoa7702V2 eoa_,
        BatchExecutorV2 batch_,
        ImmutableOwnerImplV2 immutableImpl_,
        CreateBumperV2 bumper_,
        SinkV2 sink_,
        uint256 eoaPk_,
        address alice_,
        address bob_
    ) {
        eoa = eoa_;
        batch = batch_;
        immutableImpl = immutableImpl_;
        bumper = bumper_;
        sink = sink_;
        eoaPk = eoaPk_;
        alice = alice_;
        bob = bob_;
        gChainId = 1;
    }

    function _signAuth(uint256 chainId, address impl, uint256 nonce, bool corrupt)
        internal
        view
        returns (Eoa7702V2.Auth memory)
    {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(eoaPk, eoa.authDigest(chainId, impl, nonce));
        if (corrupt) s = bytes32(uint256(s) ^ 1);
        return Eoa7702V2.Auth(chainId, impl, nonce, v - 27, r, uint256(s));
    }

    function _implOf(uint256 seed) internal view returns (address) {
        uint256 k = seed % 4;
        if (k == 0) return address(batch);
        if (k == 1) return address(immutableImpl);
        if (k == 2) return address(bumper);
        return address(0);
    }

    // Sponsor-submitted single tuple, modes as in V1 plus refund
    // accounting: applied on a non-empty authority refunds 12500,
    // skipped refunds 0, precharge is always 25000.
    function authorizeSponsored(uint256 implSeed, uint256 modeSeed) external {
        address impl = _implOf(implSeed);
        uint256 mode = modeSeed % 5;
        uint256 chainId = gChainId;
        uint256 nonce = gNonce;
        bool corrupt = false;
        bool expectApplied = true;
        if (mode == 1) {
            chainId = 0;
        } else if (mode == 2) {
            chainId = gChainId + 100;
            expectApplied = false;
        } else if (mode == 3) {
            nonce = gNonce + 1;
            expectApplied = false;
        } else if (mode == 4) {
            corrupt = true;
            expectApplied = false;
        }
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = _signAuth(chainId, impl, nonce, corrupt);
        (uint256 applied, uint256 refundCounter, bool execOk) =
            eoa.__processSetCodeTx(false, 0, list, address(0), "");
        if (!execOk) badFailure++;
        if ((applied == 1) != expectApplied) {
            if (applied == 1) badSuccess++;
            else badFailure++;
        }
        if (refundCounter != (expectApplied ? 12500 : 0)) badFailure++;
        if (eoa.intrinsicAuthCost(1) != 25000) badFailure++;
        if (applied == 1) {
            gDelegate = impl;
            gNonce++;
        }
    }

    // Self-submitted: sender nonce burns first, so the tuple must
    // carry gNonce+1; carrying gNonce is the classic skip.
    function authorizeSelf(uint256 implSeed, bool signTxNonce) external {
        address impl = _implOf(implSeed);
        uint256 tupleNonce = signTxNonce ? gNonce : gNonce + 1;
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = _signAuth(gChainId, impl, tupleNonce, false);
        (uint256 applied, uint256 refundCounter,) = eoa.__processSetCodeTx(true, gNonce, list, address(0), "");
        gNonce++; // sender nonce always burns
        if (signTxNonce) {
            if (applied != 0 || refundCounter != 0) badSuccess++;
        } else {
            if (applied != 1 || refundCounter != 12500) badFailure++;
            gDelegate = impl;
            gNonce++;
        }
    }

    function switchChain(uint256 seed) external {
        gChainId = 1 + (seed % 3);
        eoa.__setChainId(gChainId);
    }

    function initialize(uint256 callerSeed) external {
        address caller = callerSeed % 2 == 0 ? alice : bob;
        bool expectOk = gDelegate == address(batch) && !gInitialized;
        vm.prank(caller);
        try BatchExecutorV2(payable(address(eoa))).initialize(caller) {
            if (!expectOk) badSuccess++;
            gInitialized = true;
            gOwner = caller;
        } catch {
            if (expectOk) badFailure++;
        }
    }

    function bumpEpoch() external {
        bool expectOk = gDelegate == address(batch) && gInitialized;
        vm.prank(gInitialized ? gOwner : alice);
        try BatchExecutorV2(payable(address(eoa))).bumpEpoch() {
            if (!expectOk) badSuccess++;
            gEpoch++;
        } catch {
            if (expectOk) badFailure++;
        }
    }

    function executeEpochBatch(uint256 amountSeed, bool staleEpoch) external {
        uint256 amount = bound(amountSeed, 0, 0.1 ether);
        BatchExecutorV2.Call[] memory calls = new BatchExecutorV2.Call[](1);
        calls[0] = BatchExecutorV2.Call(address(sink), amount, abi.encodeCall(SinkV2.ping, ()));
        uint256 epoch_ = staleEpoch ? gEpoch + 1 : gEpoch;
        bytes32 digest = batch.digestForEpoch(address(eoa), calls, gExecNonce, epoch_);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(eoaPk, digest);
        bool expectOk = gDelegate == address(batch) && !staleEpoch && address(eoa).balance >= amount;
        vm.prank(alice);
        try BatchExecutorV2(payable(address(eoa))).executeWithSigEpoch(calls, gExecNonce, epoch_, v, r, s) {
            if (!expectOk) badSuccess++;
            gExecNonce++;
        } catch {
            if (expectOk) badFailure++;
        }
    }

    // Anyone may drive delegated CREATE code: account nonce
    // advances with no key involvement.
    function spawnViaDelegate() external {
        bool expectOk = gDelegate == address(bumper);
        vm.prank(bob);
        try CreateBumperV2(payable(address(eoa))).spawn() {
            if (!expectOk) badSuccess++;
            gNonce++;
        } catch {
            if (expectOk) badFailure++;
        }
    }

    function fund(uint256 amountSeed) external {
        uint256 amount = bound(amountSeed, 1, 5 ether);
        vm.deal(address(eoa), address(eoa).balance + amount);
        totalFunded += amount;
    }
}

contract Eip7702InvariantV2Test is StdInvariant, Test {
    uint256 internal constant EOA_PK = 0xA11CE;
    address internal eoaAddr;
    Eoa7702V2 internal eoa;
    BatchExecutorV2 internal batch;
    ImmutableOwnerImplV2 internal immutableImpl;
    SessionImplV2 internal session;
    CreateBumperV2 internal bumper;
    SinkV2 internal sink;
    CodeClassifierV2 internal classifier;
    Eip7702V2Handler internal handler;
    address internal alice = makeAddr("alice");
    address internal bob = makeAddr("bob");
    address internal attacker = makeAddr("attacker");

    function setUp() public {
        eoaAddr = vm.addr(EOA_PK);
        eoa = new Eoa7702V2(eoaAddr, true);
        batch = new BatchExecutorV2();
        immutableImpl = new ImmutableOwnerImplV2(alice);
        session = new SessionImplV2();
        bumper = new CreateBumperV2();
        sink = new SinkV2();
        classifier = new CodeClassifierV2();
        vm.deal(address(eoa), 10 ether);
        vm.deal(alice, 1 ether);
        vm.deal(bob, 1 ether);
        handler = new Eip7702V2Handler(eoa, batch, immutableImpl, bumper, sink, EOA_PK, alice, bob);
        targetContract(address(handler));
    }

    // ---- helpers ----

    function _auth(Eoa7702V2 account, uint256 chainId, address impl, uint256 nonce)
        internal
        view
        returns (Eoa7702V2.Auth memory)
    {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(EOA_PK, account.authDigest(chainId, impl, nonce));
        return Eoa7702V2.Auth(chainId, impl, nonce, v - 27, r, uint256(s));
    }

    function _submit(Eoa7702V2 account, Eoa7702V2.Auth memory a) internal returns (uint256 applied) {
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = a;
        (applied,,) = account.__processSetCodeTx(false, 0, list, address(0), "");
    }

    function _delegateTo(address impl) internal {
        assertEq(_submit(eoa, _auth(eoa, 1, impl, eoa.__nonce())), 1);
    }

    function _oneCall(address to, uint256 value) internal pure returns (BatchExecutorV2.Call[] memory calls) {
        calls = new BatchExecutorV2.Call[](1);
        calls[0] = BatchExecutorV2.Call(to, value, abi.encodeCall(SinkV2.ping, ()));
    }

    function _signBatch(BatchExecutorV2.Call[] memory calls, uint256 nonce)
        internal
        view
        returns (uint8 v, bytes32 r, bytes32 s)
    {
        return vm.sign(EOA_PK, batch.digestFor(address(eoa), calls, nonce));
    }

    function _execStock(
        bytes memory sigs,
        uint256[4] memory amounts,
        uint256[4] memory nonces,
        uint256 i,
        bool expectRevert
    ) internal {
        uint8 v = uint8(sigs[i * 65]);
        bytes32 r;
        bytes32 s;
        assembly {
            r := mload(add(add(sigs, 32), add(mul(i, 65), 1)))
            s := mload(add(add(sigs, 32), add(mul(i, 65), 33)))
        }
        if (expectRevert) vm.expectRevert(BatchExecutorV2.BadSignature.selector);
        BatchExecutorV2(payable(address(eoa))).executeWithSig(
            _oneCall(address(sink), amounts[i]), nonces[i], v, r, s
        );
    }

    // ---- invariants ----

    function invariant_delegateAndNonceMirrorGhost() public view {
        assertEq(eoa.__delegate(), handler.gDelegate());
        assertEq(eoa.__nonce(), handler.gNonce());
        assertEq(eoa.__extcodesize(), handler.gDelegate() == address(0) ? 0 : 23);
    }

    function invariant_noBadSuccessOrFailure() public view {
        assertEq(handler.badSuccess(), 0);
        assertEq(handler.badFailure(), 0);
    }

    function invariant_storageMirrorsGhost() public view {
        assertEq(address(uint160(uint256(vm.load(address(eoa), bytes32(uint256(0)))))), handler.gOwner());
        assertEq(uint256(vm.load(address(eoa), bytes32(uint256(1)))), handler.gExecNonce());
        assertEq(uint256(vm.load(address(eoa), bytes32(uint256(2)))) != 0, handler.gInitialized());
        assertEq(uint256(vm.load(address(eoa), bytes32(uint256(3)))), handler.gEpoch());
    }

    function invariant_ethConserved() public view {
        uint256 sum = address(eoa).balance + alice.balance + bob.balance + address(sink).balance
            + address(batch).balance + address(immutableImpl).balance + address(bumper).balance;
        assertEq(sum, 12 ether + handler.totalFunded());
    }

    // ---- A: revival bound, epoch, permit, session ----

    function testA_stockpileBoundGapAndMutualExclusion() public {
        _delegateTo(address(batch));
        // Stock: two signatures at nonce 0, one at 1, one at 3.
        // Distinct S = {0,1,3}, bound min(3, 3-0+1) = 3, but the
        // gap at 2 strands nonce 3: only 2 land.
        uint256[4] memory amounts = [uint256(1 ether), 2 ether, 1 ether, 1 ether];
        uint256[4] memory nonces = [uint256(0), 0, 1, 3];
        bytes memory sigs;
        for (uint256 i = 0; i < 4; i++) {
            (uint8 v, bytes32 r, bytes32 s) = _signBatch(_oneCall(address(sink), amounts[i]), nonces[i]);
            sigs = abi.encodePacked(sigs, v, r, s);
        }
        _execStock(sigs, amounts, nonces, 0, false);
        // Same-nonce stock is mutually exclusive.
        _execStock(sigs, amounts, nonces, 1, true);
        _execStock(sigs, amounts, nonces, 2, false);
        // Gap at 2: nonce-3 signature is stranded stock.
        _execStock(sigs, amounts, nonces, 3, true);
        assertEq(address(sink).balance, 2 ether);
        assertEq(BatchExecutorV2(payable(address(eoa))).execNonce(), 2);
    }

    function testA_stockpileBoundTightWhenConsecutive() public {
        _delegateTo(address(batch));
        for (uint256 n = 0; n < 3; n++) {
            BatchExecutorV2.Call[] memory c = _oneCall(address(sink), 1 ether);
            (uint8 v, bytes32 r, bytes32 s) = _signBatch(c, n);
            BatchExecutorV2(payable(address(eoa))).executeWithSig(c, n, v, r, s);
        }
        // |S| = 3, max(S)-0+1 = 3: bound achieved exactly.
        assertEq(address(sink).balance, 3 ether);
    }

    function testA_authNonceAdvanceDoesNotAdvanceExecNonce() public {
        _delegateTo(address(batch));
        BatchExecutorV2.Call[] memory c = _oneCall(address(sink), 1 ether);
        (uint8 v, bytes32 r, bytes32 s) = _signBatch(c, 0);
        // Clear and re-delegate repeatedly: authorization nonce
        // climbs, execNonce never moves, old signature revives.
        for (uint256 i = 0; i < 3; i++) {
            _delegateTo(address(0));
            _delegateTo(address(batch));
        }
        assertEq(eoa.__nonce(), 7);
        assertEq(BatchExecutorV2(payable(address(eoa))).execNonce(), 0);
        BatchExecutorV2(payable(address(eoa))).executeWithSig(c, 0, v, r, s);
        assertEq(address(sink).balance, 1 ether);
    }

    function testA_epochBumpKillsOldSignatures() public {
        _delegateTo(address(batch));
        BatchExecutorV2(payable(address(eoa))).initialize(alice);
        BatchExecutorV2.Call[] memory c = _oneCall(address(sink), 1 ether);
        (uint8 v, bytes32 r, bytes32 s) =
            vm.sign(EOA_PK, batch.digestForEpoch(address(eoa), c, 0, 0));
        vm.prank(alice);
        BatchExecutorV2(payable(address(eoa))).bumpEpoch();
        vm.expectRevert(BatchExecutorV2.BadEpoch.selector);
        BatchExecutorV2(payable(address(eoa))).executeWithSigEpoch(c, 0, 0, v, r, s);
        // Fresh signature under the new epoch lands.
        (v, r, s) = vm.sign(EOA_PK, batch.digestForEpoch(address(eoa), c, 0, 1));
        BatchExecutorV2(payable(address(eoa))).executeWithSigEpoch(c, 0, 1, v, r, s);
        assertEq(address(sink).balance, 1 ether);
    }

    function testA_epochFirstFalsePointClearRunsNoHook() public {
        _delegateTo(address(batch));
        BatchExecutorV2(payable(address(eoa))).initialize(alice);
        BatchExecutorV2.Call[] memory c = _oneCall(address(sink), 1 ether);
        (uint8 v, bytes32 r, bytes32 s) =
            vm.sign(EOA_PK, batch.digestForEpoch(address(eoa), c, 0, 0));
        // Owner clears by authorization only -- no hook, no bump --
        // then re-delegates to the same implementation. The old
        // epoch is read back and the old signature revives.
        _delegateTo(address(0));
        _delegateTo(address(batch));
        assertEq(BatchExecutorV2(payable(address(eoa))).epoch(), 0);
        BatchExecutorV2(payable(address(eoa))).executeWithSigEpoch(c, 0, 0, v, r, s);
        assertEq(address(sink).balance, 1 ether);
    }

    function testA_epochUnboundVerifierStillRevives() public {
        _delegateTo(address(batch));
        BatchExecutorV2(payable(address(eoa))).initialize(alice);
        BatchExecutorV2.Call[] memory c = _oneCall(address(sink), 1 ether);
        (uint8 v, bytes32 r, bytes32 s) = _signBatch(c, 0);
        vm.prank(alice);
        BatchExecutorV2(payable(address(eoa))).bumpEpoch();
        _delegateTo(address(0));
        _delegateTo(address(batch));
        // Legacy verifier never checks epoch: bump bought nothing.
        BatchExecutorV2(payable(address(eoa))).executeWithSig(c, 0, v, r, s);
        assertEq(address(sink).balance, 1 ether);
    }

    function testA_permitNeverDiesWithDelegation() public {
        PermitTokenV2 token = new PermitTokenV2(eoaAddr, 100);
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) =
            vm.sign(EOA_PK, token.permitDigest(eoaAddr, attacker, 40, 0, deadline));
        _delegateTo(address(batch));
        _delegateTo(address(0)); // cleared: permit unaffected
        token.permit(eoaAddr, attacker, 40, deadline, v, r, s);
        vm.prank(attacker);
        token.transferFrom(eoaAddr, attacker, 40);
        assertEq(token.balanceOf(attacker), 40);
        // Replay dies on the token nonce, not on delegation state.
        _delegateTo(address(batch));
        vm.expectRevert(PermitTokenV2.BadSignature.selector);
        token.permit(eoaAddr, attacker, 40, deadline, v, r, s);
    }

    function testA_sessionGrantRevivesUnboundedCalls() public {
        _delegateTo(address(session));
        SessionImplV2(payable(address(eoa))).initializeSession(attacker, 1 ether, block.timestamp + 1 days);
        // One grant, many calls: signature count bounds nothing.
        for (uint256 i = 0; i < 5; i++) {
            vm.prank(attacker);
            SessionImplV2(payable(address(eoa))).sessionSpend(attacker, 1 ether);
        }
        assertEq(attacker.balance, 5 ether);
        // Clear + re-delegate: grant resurrects verbatim.
        _delegateTo(address(0));
        _delegateTo(address(session));
        vm.prank(attacker);
        SessionImplV2(payable(address(eoa))).sessionSpend(attacker, 1 ether);
        assertEq(attacker.balance, 6 ether);
        // Only expiry (checked by the verifier) ends it.
        vm.warp(block.timestamp + 2 days);
        vm.prank(attacker);
        vm.expectRevert(SessionImplV2.Expired.selector);
        SessionImplV2(payable(address(eoa))).sessionSpend(attacker, 1 ether);
    }

    // ---- B: initialization window ----

    function testB_sameTxInitRevertLeavesDelegatedUninitialized() public {
        // Atomic attempt: authorization + initialize(0) in one
        // set-code tx. Execution reverts, delegation stands.
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = _auth(eoa, 1, address(batch), 0);
        bytes memory initCall = abi.encodeCall(BatchExecutorV2.initialize, (address(0)));
        (uint256 applied,, bool execOk) =
            eoa.__processSetCodeTx(false, 0, list, address(eoa), initCall);
        assertEq(applied, 1);
        assertFalse(execOk);
        assertEq(eoa.__delegate(), address(batch));
        assertFalse(BatchExecutorV2(payable(address(eoa))).initialized());
        // Race still open: attacker initializes first.
        vm.prank(attacker);
        BatchExecutorV2(payable(address(eoa))).initialize(attacker);
        assertEq(BatchExecutorV2(payable(address(eoa))).owner(), attacker);
    }

    function testB_sponsorRaceAuthWinnerNotInitWinner() public {
        // Sponsor holds the tuple and plans atomic initialize.
        // Attacker lands the same bearer tuple first, with their
        // own initialize in the execution leg.
        Eoa7702V2.Auth memory tuple = _auth(eoa, 1, address(batch), 0);
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = tuple;
        bytes memory attackerInit = abi.encodeCall(BatchExecutorV2.initialize, (attacker));
        (uint256 applied,, bool execOk) =
            eoa.__processSetCodeTx(false, 0, list, address(eoa), attackerInit);
        assertEq(applied, 1);
        assertTrue(execOk);
        // Sponsor's transaction: tuple now skipped (nonce burned)
        // but the body still executes -- here it reverts on
        // AlreadyInitialized, proving skip is not tx failure.
        bytes memory sponsorInit = abi.encodeCall(BatchExecutorV2.initialize, (alice));
        (applied,, execOk) = eoa.__processSetCodeTx(false, 0, list, address(eoa), sponsorInit);
        assertEq(applied, 0);
        assertFalse(execOk);
        assertEq(BatchExecutorV2(payable(address(eoa))).owner(), attacker);
    }

    function testB_signedInitParamsCloseTheRace() public {
        _delegateTo(address(batch));
        (uint8 v, bytes32 r, bytes32 s) =
            vm.sign(EOA_PK, batch.initDigestFor(address(eoa), alice));
        // Front-runner cannot substitute their own address.
        vm.prank(attacker);
        vm.expectRevert(BatchExecutorV2.BadSignature.selector);
        BatchExecutorV2(payable(address(eoa))).initializeWithSig(attacker, v, r, s);
        // Anyone may land the authorized parameters.
        vm.prank(attacker);
        BatchExecutorV2(payable(address(eoa))).initializeWithSig(alice, v, r, s);
        assertEq(BatchExecutorV2(payable(address(eoa))).owner(), alice);
    }

    function testB_immutableOwnerSharedImplConfusion() public {
        // Second EOA under a different key, same shared
        // implementation.
        _delegateTo(address(immutableImpl));
        uint256 bobPk = 0xB0B;
        Eoa7702V2 eoa3 = new Eoa7702V2(vm.addr(bobPk), true);
        vm.deal(address(eoa3), 4 ether);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(bobPk, eoa3.authDigest(1, address(immutableImpl), 0));
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = Eoa7702V2.Auth(1, address(immutableImpl), 0, v - 27, r, uint256(s));
        (uint256 applied,,) = eoa3.__processSetCodeTx(false, 0, list, address(0), "");
        assertEq(applied, 1);
        // Immutable owner alice executes on BOTH accounts.
        ImmutableOwnerImplV2.Call[] memory c1 = new ImmutableOwnerImplV2.Call[](1);
        c1[0] = ImmutableOwnerImplV2.Call(address(sink), 3 ether, abi.encodeCall(SinkV2.ping, ()));
        vm.prank(alice);
        ImmutableOwnerImplV2(payable(address(eoa))).ownerExecute(c1);
        vm.prank(alice);
        ImmutableOwnerImplV2(payable(address(eoa3))).ownerExecute(c1);
        assertEq(address(sink).balance, 6 ether);
        // Neither account key controls execution.
        vm.prank(eoaAddr);
        vm.expectRevert(ImmutableOwnerImplV2.NotOwner.selector);
        ImmutableOwnerImplV2(payable(address(eoa))).ownerExecute(c1);
        vm.prank(vm.addr(bobPk));
        vm.expectRevert(ImmutableOwnerImplV2.NotOwner.selector);
        ImmutableOwnerImplV2(payable(address(eoa3))).ownerExecute(c1);
        // Clearing one leaves the other fully controlled.
        _delegateTo(address(0));
        c1[0] = ImmutableOwnerImplV2.Call(address(sink), 1 ether, abi.encodeCall(SinkV2.ping, ()));
        vm.prank(alice);
        ImmutableOwnerImplV2(payable(address(eoa3))).ownerExecute(c1);
        assertEq(address(eoa3).balance, 0);
    }

    // ---- C: wildcard replay economics ----

    function testC_wildcardClearReplayDoS() public {
        // Chain 2 instance of the same account (same key), nonce
        // aligned at 1 after delegating there.
        Eoa7702V2 chain2 = new Eoa7702V2(eoaAddr, true);
        chain2.__setChainId(2);
        vm.deal(address(chain2), 5 ether);
        _delegateTo(address(batch)); // chain 1, nonce now 1
        assertEq(_submit(chain2, _auth(chain2, 2, address(batch), 0)), 1); // chain 2, nonce now 1
        // Wildcard clear signed for chain 1 lands on chain 2 too.
        Eoa7702V2.Auth memory wildClear = _auth(eoa, 0, address(0), 1);
        assertEq(_submit(chain2, wildClear), 1);
        assertEq(chain2.__delegate(), address(0));
        // Chain-bound clear does not travel.
        Eoa7702V2.Auth memory boundClear = _auth(eoa, 1, address(0), 1);
        assertEq(_submit(chain2, boundClear), 0);
        // Recovery needs a fresh tuple at the moved nonce; the
        // old delegation tuple is dead on chain 2.
        assertEq(_submit(chain2, _auth(chain2, 2, address(batch), 0)), 0);
        assertEq(_submit(chain2, _auth(chain2, 2, address(batch), 2)), 1);
        assertEq(chain2.__delegate(), address(batch));
    }

    function testC_freshAccountDeterministicAlignment() public {
        // Fresh accounts: nonce 0 on every chain. One wildcard
        // tuple covers both; a chain-bound tuple covers one.
        Eoa7702V2 fresh1 = new Eoa7702V2(eoaAddr, false);
        Eoa7702V2 fresh2 = new Eoa7702V2(eoaAddr, false);
        fresh2.__setChainId(2);
        Eoa7702V2.Auth memory wild = _auth(fresh1, 0, address(batch), 0);
        assertEq(_submit(fresh1, wild), 1);
        assertEq(_submit(fresh2, wild), 1);
        Eoa7702V2 fresh3 = new Eoa7702V2(eoaAddr, false);
        fresh3.__setChainId(2);
        Eoa7702V2.Auth memory bound = _auth(fresh3, 1, address(batch), 0);
        assertEq(_submit(fresh3, bound), 0);
    }

    function testC_paddingNonceImpossibleWithoutKey() public {
        // Transfers do not move the nonce.
        vm.prank(alice);
        (bool ok,) = address(eoa).call{value: 0.5 ether}("");
        assertTrue(ok);
        assertEq(eoa.__nonce(), 0);
        // Forged tuples do not move the nonce.
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(0xBAD, eoa.authDigest(0, address(batch), 0));
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = Eoa7702V2.Auth(0, address(batch), 0, v - 27, r, uint256(s));
        (uint256 applied,,) = eoa.__processSetCodeTx(false, 0, list, address(0), "");
        assertEq(applied, 0);
        assertEq(eoa.__nonce(), 0);
        // Only the key (tx or tuple) advances it.
        eoa.__sendTx(0);
        assertEq(eoa.__nonce(), 1);
    }

    function testC_delegatedCreatePathPadsAndGriefs() public {
        _delegateTo(address(bumper)); // nonce 1
        // Pending tuple signed at nonce 1.
        Eoa7702V2.Auth memory pending = _auth(eoa, 1, address(batch), 1);
        // Anyone drives the delegated CREATE: nonce advances
        // with no key, pending tuple dies.
        vm.prank(attacker);
        CreateBumperV2(payable(address(eoa))).spawn();
        assertEq(eoa.__nonce(), 2);
        assertEq(_submit(eoa, pending), 0);
        assertEq(eoa.__delegate(), address(bumper));
    }

    // ---- D: production semantics ----

    function testD_selfSubmitNonceExactlyTxPlusOne() public {
        // Signing the tx nonce: skipped, sender nonce still burns.
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = _auth(eoa, 1, address(batch), 0);
        (uint256 applied,,) = eoa.__processSetCodeTx(true, 0, list, address(0), "");
        assertEq(applied, 0);
        assertEq(eoa.__delegate(), address(0));
        assertEq(eoa.__nonce(), 1);
        // Signing txNonce+1: applied, account ends at txNonce+2.
        list[0] = _auth(eoa, 1, address(batch), 2);
        (applied,,) = eoa.__processSetCodeTx(true, 1, list, address(0), "");
        assertEq(applied, 1);
        assertEq(eoa.__delegate(), address(batch));
        assertEq(eoa.__nonce(), 3);
        // Sponsor-submitted tuple carries the current nonce.
        assertEq(_submit(eoa, _auth(eoa, 1, address(0), 3)), 1);
        assertEq(eoa.__nonce(), 4);
    }

    function testD_multipleSelfTuplesMustBeConsecutive() public {
        // [tx+1, tx+2] in order: both apply, last wins.
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](2);
        list[0] = _auth(eoa, 1, address(batch), 1);
        list[1] = _auth(eoa, 1, address(session), 2);
        (uint256 applied,,) = eoa.__processSetCodeTx(true, 0, list, address(0), "");
        assertEq(applied, 2);
        assertEq(eoa.__delegate(), address(session));
        assertEq(eoa.__nonce(), 3);
        // Reversed order on a fresh account: first tuple's nonce
        // is ahead of the account, skipped; second applies.
        Eoa7702V2 fresh = new Eoa7702V2(eoaAddr, true);
        vm.deal(address(fresh), 1 ether);
        list[0] = _auth(fresh, 1, address(session), 2);
        list[1] = _auth(fresh, 1, address(batch), 1);
        (applied,,) = fresh.__processSetCodeTx(true, 0, list, address(0), "");
        assertEq(applied, 1);
        assertEq(fresh.__delegate(), address(batch));
        assertEq(fresh.__nonce(), 2);
    }

    function testD_singleHopDesignatorHaltsNotLoops() public {
        // eoa2 delegates to batch; eoa delegates to eoa2. Calls to
        // eoa resolve one hop and execute designator bytes: 0xef
        // exceptional halt consuming all forwarded gas.
        Eoa7702V2 eoa2 = new Eoa7702V2(eoaAddr, true);
        vm.deal(address(eoa2), 1 ether);
        assertEq(_submit(eoa2, _auth(eoa2, 1, address(batch), 0)), 1);
        _delegateTo(address(eoa2));
        uint256 gasBefore = gasleft();
        (bool ok,) = address(eoa).call{gas: 100_000}(abi.encodeWithSignature("owner()"));
        uint256 gasSpent = gasBefore - gasleft();
        assertFalse(ok);
        assertGt(gasSpent, 100_000); // forwarded stipend fully consumed
        // Clearing is protocol-level and still lands.
        _delegateTo(address(0));
        assertEq(eoa.__delegate(), address(0));
        // Self-delegation is the same halt, not V1's loop.
        _delegateTo(address(eoa));
        (ok,) = address(eoa).call{gas: 100_000}(abi.encodeWithSignature("owner()"));
        assertFalse(ok);
        _delegateTo(address(0));
        assertEq(eoa.__delegate(), address(0));
    }

    function testD_extcodehashIsDesignatorHashYetOriginates() public {
        _delegateTo(address(batch));
        (uint256 size, bytes32 codeHash, bool isContract) = classifier.classify(eoa);
        assertEq(size, 23);
        assertTrue(isContract);
        assertEq(codeHash, keccak256(abi.encodePacked(hex"ef0100", address(batch))));
        // Neither the implementation hash nor the empty hash.
        assertTrue(codeHash != address(batch).codehash);
        assertTrue(codeHash != keccak256(""));
        assertTrue(classifier.wouldCallReceiverHook(eoa));
        // Yet the account still originates transactions.
        eoa.__sendTx(eoa.__nonce());
        // Cleared: codeless classification returns.
        _delegateTo(address(0));
        (size, codeHash, isContract) = classifier.classify(eoa);
        assertEq(size, 0);
        assertFalse(isContract);
        assertEq(codeHash, keccak256(""));
    }

    function testD_gasAccountingDuplicateSkippedEmpty() public {
        // Duplicate valid tuple: precharge 2*25000, applied once,
        // refund counter +12500 once (skipped earns nothing).
        Eoa7702V2.Auth memory tuple = _auth(eoa, 1, address(batch), 0);
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](2);
        list[0] = tuple;
        list[1] = tuple;
        assertEq(eoa.intrinsicAuthCost(2), 50000);
        (uint256 applied, uint256 refundCounter,) =
            eoa.__processSetCodeTx(false, 0, list, address(0), "");
        assertEq(applied, 1);
        assertEq(refundCounter, 12500);
        // All-skipped list: full precharge, zero refund.
        list[0] = _auth(eoa, 999, address(batch), 1);
        list[1] = _auth(eoa, 999, address(batch), 1);
        (applied, refundCounter,) = eoa.__processSetCodeTx(false, 0, list, address(0), "");
        assertEq(applied, 0);
        assertEq(refundCounter, 0);
        assertEq(eoa.intrinsicAuthCost(2), 50000);
        // Empty authority: first applied tuple refunds 0 (account
        // creation is the expensive case), the next sequential
        // tuple refunds 12500 because the account now exists.
        Eoa7702V2 fresh = new Eoa7702V2(eoaAddr, false);
        list[0] = _auth(fresh, 1, address(batch), 0);
        list[1] = _auth(fresh, 1, address(session), 1);
        (applied, refundCounter,) = fresh.__processSetCodeTx(false, 0, list, address(0), "");
        assertEq(applied, 2);
        assertEq(refundCounter, 12500);
    }

    function testD_encodingInvalidWholeTxVsSkip() public {
        // Empty list invalidates the transaction.
        Eoa7702V2.Auth[] memory empty = new Eoa7702V2.Auth[](0);
        vm.expectRevert(Eoa7702V2.TxInvalid.selector);
        eoa.__processSetCodeTx(false, 0, empty, address(0), "");
        // Encoding bound: nonce >= 2**64 invalidates the WHOLE
        // tx -- the valid tuple ahead of it is not applied.
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](2);
        list[0] = _auth(eoa, 1, address(batch), 0);
        list[1] = _auth(eoa, 1, address(batch), 2 ** 64);
        vm.expectRevert(Eoa7702V2.TxInvalid.selector);
        eoa.__processSetCodeTx(false, 0, list, address(0), "");
        assertEq(eoa.__delegate(), address(0));
        assertEq(eoa.__nonce(), 0);
        // y_parity >= 2**8 also invalidates.
        Eoa7702V2.Auth[] memory one = new Eoa7702V2.Auth[](1);
        one[0] = _auth(eoa, 1, address(batch), 0);
        one[0].yParity = 256;
        vm.expectRevert(Eoa7702V2.TxInvalid.selector);
        eoa.__processSetCodeTx(false, 0, one, address(0), "");
        // Processing failures only skip: y_parity 2, high-s,
        // nonce == 2**64-1, contract-code authority.
        one[0] = _auth(eoa, 1, address(batch), 0);
        one[0].yParity = 2;
        (uint256 applied,,) = eoa.__processSetCodeTx(false, 0, one, address(0), "");
        assertEq(applied, 0);
        one[0] = _auth(eoa, 1, address(batch), 0);
        one[0].s = SECP256K1_N - one[0].s; // high-s twin
        one[0].yParity ^= 1;
        (applied,,) = eoa.__processSetCodeTx(false, 0, one, address(0), "");
        assertEq(applied, 0);
        one[0] = _auth(eoa, 1, address(batch), 2 ** 64 - 1);
        (applied,,) = eoa.__processSetCodeTx(false, 0, one, address(0), "");
        assertEq(applied, 0);
        eoa.__setHasContractCode(true);
        one[0] = _auth(eoa, 1, address(batch), 0);
        (applied,,) = eoa.__processSetCodeTx(false, 0, one, address(0), "");
        assertEq(applied, 0);
        eoa.__setHasContractCode(false);
        assertEq(eoa.__nonce(), 0); // nothing ever burned
        assertEq(_submit(eoa, _auth(eoa, 1, address(batch), 0)), 1);
    }

    // ---- fuzz ----

    function testFuzz_refundCapBound(uint256 refundCounter, uint256 gasUsed) public view {
        refundCounter = bound(refundCounter, 0, 10_000_000);
        gasUsed = bound(gasUsed, 0, 30_000_000);
        uint256 actual = eoa.actualRefund(refundCounter, gasUsed);
        assertLe(actual, refundCounter);
        assertLe(actual, gasUsed / 5);
        assertEq(actual, refundCounter < gasUsed / 5 ? refundCounter : gasUsed / 5);
    }

    // Random stock subset of nonces 0..7: greedy execution lands
    // exactly the consecutive run from 0, never above the bound
    // min(|S|, max(S)+1).
    function testFuzz_stockpileBound(uint256 maskSeed) public {
        uint256 mask = maskSeed & 0xFF;
        _delegateTo(address(batch));
        uint256 distinct = 0;
        uint256 maxNonce = 0;
        bool any = false;
        for (uint256 n = 0; n < 8; n++) {
            if ((mask >> n) & 1 == 1) {
                distinct++;
                maxNonce = n;
                any = true;
            }
        }
        uint256 landed = 0;
        for (uint256 n = 0; n < 8; n++) {
            if ((mask >> n) & 1 == 0) break; // gap strands the rest
            BatchExecutorV2.Call[] memory c = _oneCall(address(sink), 0);
            (uint8 v, bytes32 r, bytes32 s) = _signBatch(c, n);
            BatchExecutorV2(payable(address(eoa))).executeWithSig(c, n, v, r, s);
            landed++;
        }
        assertEq(BatchExecutorV2(payable(address(eoa))).execNonce(), landed);
        if (any) {
            uint256 bound_ = distinct < maxNonce + 1 ? distinct : maxNonce + 1;
            assertLe(landed, bound_);
        } else {
            assertEq(landed, 0);
        }
    }

    function testFuzz_authProcessingMatrix(
        uint256 chainId,
        uint256 nonce,
        uint256 yParity,
        bool highS,
        bool hasCode
    ) public {
        chainId = bound(chainId, 0, 3);
        nonce = bound(nonce, 0, 2);
        yParity = bound(yParity, 0, 3);
        Eoa7702V2.Auth memory a = _auth(eoa, chainId, address(batch), nonce);
        bool sigOk = true;
        if (yParity > 1) {
            a.yParity = yParity;
            sigOk = false;
        } else if (a.yParity != yParity) {
            // Wrong parity recovers a different authority.
            a.yParity = yParity;
            sigOk = false;
        }
        if (highS) {
            a.s = SECP256K1_N - a.s;
            a.yParity ^= 1;
            sigOk = false;
        }
        eoa.__setHasContractCode(hasCode);
        bool expectApplied = sigOk && !hasCode && (chainId == 0 || chainId == 1) && nonce == 0;
        Eoa7702V2.Auth[] memory list = new Eoa7702V2.Auth[](1);
        list[0] = a;
        (uint256 applied, uint256 refundCounter,) =
            eoa.__processSetCodeTx(false, 0, list, address(0), "");
        assertEq(applied, expectApplied ? 1 : 0);
        assertEq(refundCounter, expectApplied ? 12500 : 0);
        assertEq(eoa.__nonce(), expectApplied ? 1 : 0);
        assertEq(eoa.__delegate(), expectApplied ? address(batch) : address(0));
    }
}
