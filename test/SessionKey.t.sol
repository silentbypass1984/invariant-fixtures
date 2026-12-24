// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// Session-key invariant fixture V2, one file, all mocks injected.
// V1 pinned (target, selector) allowlist + cumulative ETH cap + expiry +
// instant revoke. V2 measures the four ways that policy still leaks,
// each bound re-measured locally (V2 after adversarial review):
//   A. Parameter-level policy. The V1 cap binds native ETH only:
//      allowlisted (token, transfer) with value 0 drains every token,
//      (token, approve) hands the drain to a spender. V2 decodes the
//      parameters: recipient whitelist, per-call amount, cumulative
//      per-token budget (approve counts as reserved spend), unknown
//      selector default-deny, strict calldata length, and
//      transferFrom source must be the account itself (recipient and
//      amount alone do not stop spending a victim's allowance).
//   B. Failure is not free of side effects. Pure on-chain revert rolls
//      back all state and budget (upper bound zero for on-chain
//      state/value) but leaks one oracle bit per probe and burns gas;
//      an off-chain watcher acting on the seen attempt is bounded by
//      the off-chain action's value, not by the budget. Failure
//      charging is impossible inside a reverting wrapper (the charge
//      rolls back too): the charged variant must catch, refund the
//      spend, keep the fee/failure count, and return false. Fee and
//      rate limit bound probe count, never a single off-chain payout,
//      so rules carry an explicit offchainSafe attestation flag.
//   C. Periodic refresh turns a cumulative cap into a rate cap.
//      Local correction: cap * ceil(H / T) undercounts by one period
//      at arbitrary phase (spend cap just before a boundary and cap
//      just after: 2*cap inside an arbitrarily short interval). The
//      tight bound over a closed horizon H is cap * (ceil(H/T) + 1);
//      cap * ceil(H/T) holds only aligned and half-open. Unused cap
//      does not roll over (reset, not accumulate). Ops bind the epoch:
//      revoke and re-grant both bump it, killing in-flight ops even
//      when the key is active again under an identical policy.
//   D. ERC-4337 validate/execute separation. Validation proving the
//      policy at validation time proves nothing at execution: without
//      recheck, revoke/expiry/replacement between the phases still
//      executes. V2 rechecks active/epoch/validUntil at execution and
//      deducts atomically there, so many ops validated against the
//      same unspent cap still sum to at most the cap. Pre-deducting
//      at validation instead burns budget on ops that fail or never
//      execute. Packed validationData validUntil == 0 means infinite
//      in ERC-4337, not expired: V2 rejects a zero validUntil at
//      grant. Paymaster sponsorship externalises probe cost; the
//      failure charge must land on someone or probes are free to the
//      attacker (never free to the system).
// @dev Models, not production: no signatures (the entry point is
//      trusted to carry the validated op; dataHash + epoch + nonce
//      binding is what is modelled), standard ERC-20 only (nominal
//      amount accounting; fee-on-transfer/rebasing/callback tokens
//      excluded), off-chain watcher and paymaster are accounting
//      harnesses, gas is not charged to accounts by the EVM here.

bytes4 constant TRANSFER_SEL = 0xa9059cbb; // transfer(address,uint256)
bytes4 constant APPROVE_SEL = 0x095ea7b3; // approve(address,uint256)
bytes4 constant TRANSFER_FROM_SEL = 0x23b872dd; // transferFrom(address,address,uint256)

contract MockERC20V2 {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        require(balanceOf[msg.sender] >= amount, "bal");
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        require(balanceOf[from] >= amount, "bal");
        require(allowance[from][msg.sender] >= amount, "allow");
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function increaseAllowance(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] += amount;
        return true;
    }
}

contract MockTargetV2 {
    uint256 public pingCount;
    uint256 public pingValue;
    uint256 public writesBeforeRevert;

    function ping() external payable {
        pingCount += 1;
        pingValue += msg.value;
    }

    function restricted() external payable {}

    function boom() external payable {
        writesBeforeRevert += 1; // rolled back with the revert
        revert("boom");
    }

    receive() external payable {}
}

/// @notice Threshold oracle: success/failure alone leaks one bit.
contract OracleTargetV2 {
    uint256 public secret;

    constructor(uint256 secret_) {
        secret = secret_;
    }

    function probeSecret(uint256 guess) external view returns (bool) {
        if (guess < secret) revert("low");
        return true;
    }
}

/// @notice Target whose real effect is off-chain; on-chain it reverts.
contract OffchainTargetV2 {
    uint256 public onchainFlag;

    function trigger() external payable {
        onchainFlag = 1; // rolled back
        revert("offchain");
    }
}

/// @notice V1-style account: (target, selector) allowlist, cumulative
///         ETH cap only, plus a validate/store/execute split with no
///         execution-time recheck (mode 0) or validation-time
///         pre-deduction (mode 1).
contract LegacySessionAccountV2 {
    address public owner;
    uint256 public mode; // 0 = no recheck, 1 = pre-deduct at validate

    struct Policy {
        bool active;
        uint256 validUntil;
        uint256 spendLimit;
        uint256 spent;
    }

    mapping(address => Policy) public policies;
    mapping(address => mapping(address => mapping(bytes4 => bool))) public allowed;

    struct StoredOp {
        address key;
        address target;
        uint256 value;
        bytes data;
        bool exists;
    }

    StoredOp public stored;

    error NotOwner();
    error KeyNotActive();
    error KeyExpired();
    error TargetNotAllowed();
    error SpendLimitExceeded();
    error CallFailed();
    error NoStoredOp();

    constructor(address owner_, uint256 mode_) {
        owner = owner_;
        mode = mode_;
    }

    receive() external payable {}

    function grant(address key, uint256 validUntil, uint256 spendLimit, address target, bytes4 selector) external {
        if (msg.sender != owner) revert NotOwner();
        policies[key] = Policy(true, validUntil, spendLimit, 0);
        allowed[key][target][selector] = true;
    }

    function revoke(address key) external {
        if (msg.sender != owner) revert NotOwner();
        policies[key].active = false;
    }

    function _check(address key, address target, uint256 value, bytes memory data) internal view {
        Policy storage p = policies[key];
        if (!p.active) revert KeyNotActive();
        if (block.timestamp > p.validUntil) revert KeyExpired();
        bytes4 selector = data.length >= 4 ? bytes4(data) : bytes4(0);
        if (!allowed[key][target][selector]) revert TargetNotAllowed();
        if (p.spent + value > p.spendLimit) revert SpendLimitExceeded();
    }

    function executeAsSessionKey(address target, uint256 value, bytes calldata data) external {
        _check(msg.sender, target, value, data);
        policies[msg.sender].spent += value;
        (bool ok,) = target.call{value: value}(data);
        if (!ok) revert CallFailed();
    }

    /// @notice ERC-4337-style validation: checks now, stores the op.
    ///         Mode 1 also deducts now.
    function validateAndStore(address key, address target, uint256 value, bytes calldata data) external {
        _check(key, target, value, data);
        if (mode == 1) policies[key].spent += value;
        stored = StoredOp(key, target, value, data, true);
    }

    /// @notice Execution with NO recheck of active/expiry/policy.
    ///         Mode 0 deducts here (after the call succeeds in
    ///         accounting terms); mode 1 already deducted and a
    ///         failed call does not refund.
    function executeStored() external returns (bool) {
        if (!stored.exists) revert NoStoredOp();
        StoredOp memory op = stored;
        delete stored;
        (bool ok,) = op.target.call{value: op.value}(op.data);
        if (mode == 0) {
            if (!ok) revert CallFailed();
            policies[op.key].spent += op.value;
        }
        return ok;
    }
}

contract SessionKeyAccountV2 {
    address public owner;
    address public entryPoint;

    struct Policy {
        bool active;
        uint256 epoch;
        uint256 validUntil;
        uint256 ethCap;
        uint256 ethSpent;
        uint256 period; // 0 = no refresh
        uint256 periodStart;
        uint256 periodIndex;
        uint256 failFee;
        uint256 maxFails;
        uint256 failCount;
    }

    struct Rule {
        bool exists;
        address recipient;
        uint256 maxAmount;
        bool offchainSafe;
    }

    struct RuleInput {
        address target;
        bytes4 selector;
        address recipient;
        uint256 maxAmount;
        bool offchainSafe;
    }

    struct TokenBudget {
        uint256 cap;
        uint256 spent;
        uint256 periodIndex;
        uint256 epoch;
    }

    struct TokenCapInput {
        address token;
        uint256 cap;
    }

    struct ValidatedOp {
        address key;
        address target;
        uint256 value;
        bytes32 dataHash;
        uint256 epoch;
        uint256 validUntil;
        uint256 validAfter;
        uint256 nonce;
    }

    mapping(address => Policy) public policies;
    mapping(address => mapping(uint256 => mapping(address => mapping(bytes4 => Rule)))) public rules;
    mapping(address => mapping(address => TokenBudget)) public tokenBudgets;
    mapping(bytes32 => bool) public validatedOps;
    mapping(address => mapping(uint256 => bool)) public usedNonces;

    event Granted(address indexed key, uint256 epoch, uint256 validUntil);
    event Revoked(address indexed key, uint256 epoch);
    event Executed(address indexed key, address indexed target, bytes4 selector, uint256 value);
    event ExecutionFailedCharged(address indexed key, uint256 fee, uint256 failCount);

    error NotOwner();
    error NotEntryPoint();
    error KeyNotActive();
    error KeyExpired();
    error BadValidUntil();
    error UnknownSelectorOrTarget();
    error OffchainUnsafe();
    error RecipientNotAllowed();
    error AmountTooLarge();
    error MalformedCalldata();
    error SourceNotAccount();
    error EthCapExceeded();
    error TokenCapExceeded();
    error CallFailed();
    error FailureBudgetExhausted();
    error EpochMismatch();
    error OpNotValidated();
    error NonceUsed();
    error DataHashMismatch();

    constructor(address owner_, address entryPoint_) {
        owner = owner_;
        entryPoint = entryPoint_;
    }

    receive() external payable {}

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner();
        _;
    }

    /// @notice Grant/replace a policy. Every grant bumps the epoch, so
    ///         rules, token budgets and validated ops of older epochs
    ///         are dead even if the new policy is identical.
    ///         validUntil == 0 is rejected: in packed ERC-4337
    ///         validationData it means "infinite", never "expired".
    function grant(
        address key,
        uint256 validUntil,
        uint256 ethCap,
        uint256 period,
        uint256 failFee,
        uint256 maxFails,
        RuleInput[] calldata ruleInputs,
        TokenCapInput[] calldata tokenCaps
    ) external onlyOwner {
        if (validUntil == 0 || validUntil > type(uint48).max) revert BadValidUntil();
        Policy storage p = policies[key];
        p.active = true;
        p.epoch += 1;
        p.validUntil = validUntil;
        p.ethCap = ethCap;
        p.ethSpent = 0;
        p.period = period;
        p.periodStart = block.timestamp;
        p.periodIndex = 0;
        p.failFee = failFee;
        p.maxFails = maxFails;
        p.failCount = 0;
        for (uint256 i = 0; i < ruleInputs.length; i++) {
            RuleInput calldata r = ruleInputs[i];
            rules[key][p.epoch][r.target][r.selector] = Rule(true, r.recipient, r.maxAmount, r.offchainSafe);
        }
        for (uint256 i = 0; i < tokenCaps.length; i++) {
            tokenBudgets[key][tokenCaps[i].token] = TokenBudget(tokenCaps[i].cap, 0, 0, p.epoch);
        }
        emit Granted(key, p.epoch, validUntil);
    }

    /// @notice Revoke bumps the epoch too: in-flight validated ops die
    ///         and cannot revive under a later re-grant.
    function revoke(address key) external onlyOwner {
        Policy storage p = policies[key];
        p.active = false;
        p.epoch += 1;
        emit Revoked(key, p.epoch);
    }

    function _currentPeriodIndex(Policy storage p) internal view returns (uint256) {
        if (p.period == 0) return 0;
        return (block.timestamp - p.periodStart) / p.period;
    }

    /// @notice Effective spend under the current active epoch; a
    ///         revoked key reports zero (its epoch is dead).
    function ethSpentOf(address key) public view returns (uint256) {
        Policy storage p = policies[key];
        if (!p.active) return 0;
        return _currentPeriodIndex(p) > p.periodIndex ? 0 : p.ethSpent;
    }

    function failCountOf(address key) public view returns (uint256) {
        Policy storage p = policies[key];
        return _currentPeriodIndex(p) > p.periodIndex ? 0 : p.failCount;
    }

    function tokenCapOf(address key, address token) public view returns (uint256) {
        TokenBudget storage b = tokenBudgets[key][token];
        return policies[key].active && b.epoch == policies[key].epoch ? b.cap : 0;
    }

    function tokenSpentOf(address key, address token) public view returns (uint256) {
        TokenBudget storage b = tokenBudgets[key][token];
        if (!policies[key].active || b.epoch != policies[key].epoch) return 0;
        return _currentPeriodIndex(policies[key]) > b.periodIndex ? 0 : b.spent;
    }

    function _refresh(Policy storage p) internal {
        uint256 idx = _currentPeriodIndex(p);
        if (idx > p.periodIndex) {
            p.periodIndex = idx;
            p.ethSpent = 0;
            p.failCount = 0;
        }
    }

    /// @dev Decode and check parameters against the rule. Returns the
    ///      token and nominal amount for token selectors (approve
    ///      counts as reserved spend), zero otherwise.
    function _decodeCheck(address key, address target, uint256 value, bytes memory data)
        internal
        view
        returns (address token, uint256 amount)
    {
        Policy storage p = policies[key];
        if (!p.active) revert KeyNotActive();
        if (block.timestamp > p.validUntil) revert KeyExpired();
        if (data.length != 0 && data.length < 4) revert MalformedCalldata();
        bytes4 selector = data.length >= 4 ? bytes4(data) : bytes4(0);
        Rule storage rule = rules[key][p.epoch][target][selector];
        if (!rule.exists) revert UnknownSelectorOrTarget();
        if (!rule.offchainSafe) revert OffchainUnsafe();
        if (selector == TRANSFER_SEL || selector == APPROVE_SEL) {
            if (data.length != 68 || value != 0) revert MalformedCalldata();
            (address recipient, uint256 amt) = abi.decode(_slice(data, 4), (address, uint256));
            if (recipient != rule.recipient) revert RecipientNotAllowed();
            if (amt > rule.maxAmount) revert AmountTooLarge();
            return (target, amt);
        }
        if (selector == TRANSFER_FROM_SEL) {
            if (data.length != 100 || value != 0) revert MalformedCalldata();
            (address from, address recipient, uint256 amt) = abi.decode(_slice(data, 4), (address, address, uint256));
            if (from != address(this)) revert SourceNotAccount();
            if (recipient != rule.recipient) revert RecipientNotAllowed();
            if (amt > rule.maxAmount) revert AmountTooLarge();
            return (target, amt);
        }
        // Non-token call: recipient is the target itself, per-call cap
        // binds the ETH value.
        if (rule.recipient != target) revert RecipientNotAllowed();
        if (value > rule.maxAmount) revert AmountTooLarge();
        return (address(0), 0);
    }

    function _slice(bytes memory data, uint256 start) internal pure returns (bytes memory out) {
        out = new bytes(data.length - start);
        for (uint256 i = 0; i < out.length; i++) {
            out[i] = data[start + i];
        }
    }

    /// @dev Check caps against effective (post-refresh) spend and
    ///      deduct atomically before the external call (CEI).
    function _spend(address key, address target, uint256 value, bytes memory data)
        internal
        returns (address token, uint256 amount)
    {
        Policy storage p = policies[key];
        (token, amount) = _decodeCheck(key, target, value, data);
        _refresh(p);
        if (p.ethSpent + value > p.ethCap) revert EthCapExceeded();
        if (token != address(0)) {
            TokenBudget storage b = tokenBudgets[key][token];
            uint256 spent = (b.epoch == p.epoch && _currentPeriodIndex(p) <= b.periodIndex) ? b.spent : 0;
            uint256 cap = b.epoch == p.epoch ? b.cap : 0;
            if (spent + amount > cap) revert TokenCapExceeded();
            b.spent = spent + amount;
            b.periodIndex = _currentPeriodIndex(p);
            b.epoch = p.epoch;
        }
        p.ethSpent += value;
    }

    function executeAsSessionKey(address target, uint256 value, bytes calldata data) external returns (bytes memory) {
        _spend(msg.sender, target, value, data);
        (bool ok, bytes memory ret) = target.call{value: value}(data);
        if (!ok) revert CallFailed();
        emit Executed(msg.sender, target, data.length >= 4 ? bytes4(data) : bytes4(0), value);
        return ret;
    }

    /// @notice Charged-failure variant: catches the call failure,
    ///         refunds the spend, keeps failFee + failure count, and
    ///         returns false instead of reverting (a reverting wrapper
    ///         would roll the charge back with everything else).
    ///         The fee/count budget is checked BEFORE the call, so an
    ///         exhausted failure budget blocks the probe itself, not
    ///         just its accounting. Policy denials still revert
    ///         uncharged: they reveal policy, not target secrets.
    function executeWithFailureCharge(address target, uint256 value, bytes calldata data) external returns (bool) {
        Policy storage p = policies[msg.sender];
        _decodeCheck(msg.sender, target, value, data);
        _refresh(p);
        if (p.failCount >= p.maxFails || p.ethSpent + p.failFee > p.ethCap) {
            revert FailureBudgetExhausted();
        }
        (address token, uint256 amount) = _spend(msg.sender, target, value, data);
        (bool ok,) = target.call{value: value}(data);
        if (ok) {
            emit Executed(msg.sender, target, data.length >= 4 ? bytes4(data) : bytes4(0), value);
            return true;
        }
        p.ethSpent -= value;
        if (token != address(0)) tokenBudgets[msg.sender][token].spent -= amount;
        p.ethSpent += p.failFee;
        p.failCount += 1;
        emit ExecutionFailedCharged(msg.sender, p.failFee, p.failCount);
        return false;
    }

    /// @notice ERC-4337-style validation: checks policy now, deducts
    ///         nothing, consumes no nonce. Returns the op bound to
    ///         the current epoch and packed validationData
    ///         (authorizer | validUntil << 160 | validAfter << 208).
    function validateOp(address key, address target, uint256 value, bytes calldata data, uint256 nonce)
        external
        returns (ValidatedOp memory op, uint256 validationData)
    {
        Policy storage p = policies[key];
        (address token, uint256 amount) = _decodeCheck(key, target, value, data);
        if (ethSpentOf(key) + value > p.ethCap) revert EthCapExceeded();
        if (token != address(0) && tokenSpentOf(key, token) + amount > tokenCapOf(key, token)) {
            revert TokenCapExceeded();
        }
        op = ValidatedOp(key, target, value, keccak256(data), p.epoch, p.validUntil, 0, nonce);
        validatedOps[keccak256(abi.encode(op))] = true;
        validationData = (p.validUntil << 160);
    }

    /// @notice Execution rechecks everything that could have changed
    ///         since validation and deducts atomically here.
    function executeValidated(ValidatedOp calldata op, bytes calldata data) external returns (bytes memory) {
        if (msg.sender != entryPoint) revert NotEntryPoint();
        bytes32 opHash = keccak256(abi.encode(op));
        if (!validatedOps[opHash]) revert OpNotValidated();
        if (keccak256(data) != op.dataHash) revert DataHashMismatch();
        Policy storage p = policies[op.key];
        if (!p.active) revert KeyNotActive();
        if (op.epoch != p.epoch) revert EpochMismatch();
        if (block.timestamp > op.validUntil || block.timestamp > p.validUntil) revert KeyExpired();
        if (block.timestamp < op.validAfter) revert KeyExpired();
        if (usedNonces[op.key][op.nonce]) revert NonceUsed();
        delete validatedOps[opHash];
        usedNonces[op.key][op.nonce] = true;
        _spend(op.key, op.target, op.value, data);
        (bool ok, bytes memory ret) = op.target.call{value: op.value}(data);
        if (!ok) revert CallFailed();
        emit Executed(op.key, op.target, data.length >= 4 ? bytes4(data) : bytes4(0), op.value);
        return ret;
    }

    /// @notice ERC-4337 packing semantics: validUntil field 0 is
    ///         infinite, not zero.
    function legacyValidUntil(uint256 validationData) public pure returns (uint256) {
        uint256 vu = (validationData >> 160) & type(uint48).max;
        return vu == 0 ? type(uint48).max : vu;
    }

    /// @notice Tight period count touched by a closed horizon H with
    ///         period T at arbitrary phase: ceil(H/T) + 1.
    function maxPeriodsTouched(uint256 horizon, uint256 period) public pure returns (uint256) {
        if (period == 0) return 1;
        return (horizon + period - 1) / period + 1;
    }
}

/// @notice Paymaster accounting harness: sponsorship moves probe cost
///         off the attacker, it does not delete it.
contract PaymasterMockV2 {
    uint256 public budget;
    uint256 public sponsoredOps;
    uint256 public attackerPaid;

    constructor(uint256 budget_) {
        budget = budget_;
    }

    function sponsor(uint256 cost) external {
        require(budget >= cost, "pm budget");
        budget -= cost;
        sponsoredOps += 1;
    }
}

contract SessionKeyV2Handler is Test {
    SessionKeyAccountV2 public account;
    MockERC20V2 public token;
    MockTargetV2 public target;
    address public owner;
    address public key;
    address public recipient;
    address public attacker;
    address public victim;
    address public spender;

    uint256 public constant MAX_PER_CALL = 200;
    uint256 public constant MAX_ETH_PER_CALL = 2 ether;

    // ghost mirror, including parameter decoding outcomes
    bool public gActive;
    uint256 public gValidUntil;
    uint256 public gEthCap;
    uint256 public gTokenCap;
    uint256 public gPeriod;
    uint256 public gGrantTime;
    uint256 public gEthSpent;
    uint256 public gEthPeriodIndex;
    uint256 public gTokenSpent;
    uint256 public gTokenPeriodIndex;
    uint256 public gTotalEth;
    uint256 public gTotalToken;
    uint256 public gRecipientReceived;
    uint256 public badSuccess;
    uint256 public missedSuccess;

    constructor(
        SessionKeyAccountV2 account_,
        MockERC20V2 token_,
        MockTargetV2 target_,
        address owner_,
        address key_,
        address recipient_,
        address attacker_,
        address victim_,
        address spender_
    ) {
        account = account_;
        token = token_;
        target = target_;
        owner = owner_;
        key = key_;
        recipient = recipient_;
        attacker = attacker_;
        victim = victim_;
        spender = spender_;
    }

    function _periodIndex() internal view returns (uint256) {
        if (gPeriod == 0) return 0;
        return (block.timestamp - gGrantTime) / gPeriod;
    }

    function _effEthSpent() internal view returns (uint256) {
        return _periodIndex() > gEthPeriodIndex ? 0 : gEthSpent;
    }

    function _effTokenSpent() internal view returns (uint256) {
        return _periodIndex() > gTokenPeriodIndex ? 0 : gTokenSpent;
    }

    function grant(uint256 ethCapSeed, uint256 tokenCapSeed, uint256 periodSeed, uint256 ttlSeed) external {
        uint256 ethCap = bound(ethCapSeed, 0, 5 ether);
        uint256 tokenCap = bound(tokenCapSeed, 0, 500);
        uint256 period = periodSeed % 3 == 0 ? 0 : (periodSeed % 3 == 1 ? 100 : 1000);
        uint256 validUntil = block.timestamp + bound(ttlSeed, 0, 10000);
        if (validUntil == 0) validUntil = 1;
        SessionKeyAccountV2.RuleInput[] memory rules = new SessionKeyAccountV2.RuleInput[](5);
        rules[0] = SessionKeyAccountV2.RuleInput(address(token), TRANSFER_SEL, recipient, MAX_PER_CALL, true);
        rules[1] = SessionKeyAccountV2.RuleInput(address(token), APPROVE_SEL, spender, MAX_PER_CALL, true);
        rules[2] = SessionKeyAccountV2.RuleInput(address(token), TRANSFER_FROM_SEL, recipient, MAX_PER_CALL, true);
        rules[3] = SessionKeyAccountV2.RuleInput(
            address(target), MockTargetV2.ping.selector, address(target), MAX_ETH_PER_CALL, true
        );
        rules[4] = SessionKeyAccountV2.RuleInput(
            address(target), MockTargetV2.boom.selector, address(target), MAX_ETH_PER_CALL, true
        );
        SessionKeyAccountV2.TokenCapInput[] memory caps = new SessionKeyAccountV2.TokenCapInput[](1);
        caps[0] = SessionKeyAccountV2.TokenCapInput(address(token), tokenCap);
        vm.prank(owner);
        account.grant(key, validUntil, ethCap, period, 0, 0, rules, caps);
        gActive = true;
        gValidUntil = validUntil;
        gEthCap = ethCap;
        gTokenCap = tokenCap;
        gPeriod = period;
        gGrantTime = block.timestamp;
        gEthSpent = 0;
        gEthPeriodIndex = 0;
        gTokenSpent = 0;
        gTokenPeriodIndex = 0;
        gTotalEth = 0;
        gTotalToken = 0;
    }

    function revoke() external {
        vm.prank(owner);
        account.revoke(key);
        gActive = false;
    }

    /// @dev Modes decode to different parameter shapes; ghost predicts
    ///      the exact outcome from the decoded parameters.
    function attemptToken(uint256 modeSeed, uint256 amountSeed) external {
        uint256 mode = modeSeed % 8;
        uint256 amount = bound(amountSeed, 0, 600);
        bytes memory data;
        bool shapeOk = true;
        bool movesTokens = false;
        if (mode == 0) {
            data = abi.encodeWithSelector(TRANSFER_SEL, recipient, amount);
            movesTokens = true;
        } else if (mode == 1) {
            data = abi.encodeWithSelector(TRANSFER_SEL, attacker, amount); // wrong recipient
            shapeOk = false;
        } else if (mode == 2) {
            data = abi.encodeWithSelector(APPROVE_SEL, spender, amount); // reserved spend
        } else if (mode == 3) {
            data = abi.encodeWithSelector(APPROVE_SEL, attacker, amount);
            shapeOk = false;
        } else if (mode == 4) {
            // transferFrom self: account must have allowance to itself,
            // which it never grants, so the token call itself fails.
            data = abi.encodeWithSelector(TRANSFER_FROM_SEL, address(account), recipient, amount);
            // account never self-approves: only a zero amount clears
            // the token's allowance check
            shapeOk = amount == 0;
            movesTokens = true;
        } else if (mode == 5) {
            data = abi.encodeWithSelector(TRANSFER_FROM_SEL, victim, recipient, amount); // wrong source
            shapeOk = false;
        } else if (mode == 6) {
            data = abi.encodeWithSelector(MockERC20V2.increaseAllowance.selector, attacker, amount);
            shapeOk = false; // unknown selector, default deny
        } else {
            data = abi.encodePacked(TRANSFER_SEL, recipient, amount, uint256(1)); // trailing bytes
            shapeOk = false;
        }
        bool expectOk = gActive && block.timestamp <= gValidUntil && shapeOk && amount <= MAX_PER_CALL
            && _effTokenSpent() + amount <= gTokenCap && (!movesTokens || amount <= token.balanceOf(address(account)));
        vm.prank(key);
        try account.executeAsSessionKey(address(token), 0, data) {
            if (!expectOk) badSuccess += 1;
            gTokenSpent = _effTokenSpent() + amount;
            gTokenPeriodIndex = _periodIndex();
            gTotalToken += amount;
            if (movesTokens) gRecipientReceived += amount;
        } catch {
            if (expectOk) missedSuccess += 1;
        }
    }

    function attemptEth(uint256 modeSeed, uint256 valueSeed) external {
        uint256 mode = modeSeed % 3;
        uint256 value = bound(valueSeed, 0, 6 ether);
        bytes memory data = abi.encodeWithSelector(MockTargetV2.ping.selector);
        bool shapeOk = true;
        if (mode == 1) {
            data = abi.encodeWithSelector(MockTargetV2.restricted.selector);
            shapeOk = false;
        } else if (mode == 2) {
            data = "";
            shapeOk = false;
        }
        bool expectOk = gActive && block.timestamp <= gValidUntil && shapeOk && value <= MAX_ETH_PER_CALL
            && _effEthSpent() + value <= gEthCap && value <= address(account).balance;
        vm.prank(key);
        try account.executeAsSessionKey(address(target), value, data) {
            if (!expectOk) badSuccess += 1;
            gEthSpent = _effEthSpent() + value;
            gEthPeriodIndex = _periodIndex();
            gTotalEth += value;
        } catch {
            if (expectOk) missedSuccess += 1;
        }
    }

    function warp(uint256 dtSeed) external {
        vm.warp(block.timestamp + bound(dtSeed, 0, 2000));
    }
}

contract SessionKeyInvariantV2Test is Test {
    SessionKeyAccountV2 internal account;
    MockERC20V2 internal token;
    MockTargetV2 internal target;
    SessionKeyV2Handler internal handler;
    address internal owner = makeAddr("owner");
    address internal entryPoint = makeAddr("entryPoint");
    address internal key = makeAddr("key");
    address internal recipient = makeAddr("recipient");
    address internal attacker = makeAddr("attacker");
    address internal victim = makeAddr("victim");
    address internal spender = makeAddr("spender");

    function setUp() public {
        account = new SessionKeyAccountV2(owner, entryPoint);
        token = new MockERC20V2();
        target = new MockTargetV2();
        token.mint(address(account), 10000);
        token.mint(victim, 1000);
        vm.deal(address(account), 100 ether);
        handler = new SessionKeyV2Handler(account, token, target, owner, key, recipient, attacker, victim, spender);
        targetContract(address(handler));
    }

    function _grantStandard(uint256 validUntil, uint256 ethCap, uint256 tokenCap, uint256 period) internal {
        _grantFull(validUntil, ethCap, tokenCap, period, 0, 0);
    }

    function _grantFull(
        uint256 validUntil,
        uint256 ethCap,
        uint256 tokenCap,
        uint256 period,
        uint256 failFee,
        uint256 maxFails
    ) internal {
        SessionKeyAccountV2.RuleInput[] memory rules = new SessionKeyAccountV2.RuleInput[](6);
        rules[0] = SessionKeyAccountV2.RuleInput(address(token), TRANSFER_SEL, recipient, 200, true);
        rules[1] = SessionKeyAccountV2.RuleInput(address(token), APPROVE_SEL, spender, 200, true);
        rules[2] = SessionKeyAccountV2.RuleInput(address(token), TRANSFER_FROM_SEL, recipient, 200, true);
        rules[3] =
            SessionKeyAccountV2.RuleInput(address(target), MockTargetV2.ping.selector, address(target), 2 ether, true);
        rules[4] =
            SessionKeyAccountV2.RuleInput(address(target), MockTargetV2.boom.selector, address(target), 2 ether, true);
        rules[5] = SessionKeyAccountV2.RuleInput(
            address(target), MockTargetV2.restricted.selector, address(target), 2 ether, false
        );
        SessionKeyAccountV2.TokenCapInput[] memory caps = new SessionKeyAccountV2.TokenCapInput[](1);
        caps[0] = SessionKeyAccountV2.TokenCapInput(address(token), tokenCap);
        vm.prank(owner);
        account.grant(key, validUntil, ethCap, period, failFee, maxFails, rules, caps);
    }

    // ---- invariants ----

    function invariant_spentCapsAndGhostMirror() public view {
        assertLe(account.ethSpentOf(key), handler.gEthCap());
        assertLe(account.tokenSpentOf(key, address(token)), handler.gTokenCap());
        // ghost effective spend mirrors the account exactly
        uint256 idx = handler.gPeriod() == 0 ? 0 : (block.timestamp - handler.gGrantTime()) / handler.gPeriod();
        uint256 gEth = idx > handler.gEthPeriodIndex() ? 0 : handler.gEthSpent();
        uint256 gTok = idx > handler.gTokenPeriodIndex() ? 0 : handler.gTokenSpent();
        assertEq(account.ethSpentOf(key), handler.gActive() ? gEth : 0);
        assertEq(account.tokenSpentOf(key, address(token)), handler.gActive() ? gTok : 0);
    }

    function invariant_rateBoundCorrected() public view {
        uint256 period = handler.gPeriod();
        if (period == 0) {
            assertLe(handler.gTotalEth(), handler.gEthCap());
            assertLe(handler.gTotalToken(), handler.gTokenCap());
        } else {
            uint256 horizon = block.timestamp - handler.gGrantTime();
            uint256 periods = account.maxPeriodsTouched(horizon, period); // ceil(H/T)+1
            assertLe(handler.gTotalEth(), handler.gEthCap() * periods);
            assertLe(handler.gTotalToken(), handler.gTokenCap() * periods);
        }
    }

    function invariant_tokenConservationAndAttackerEmpty() public view {
        assertEq(token.balanceOf(address(account)) + token.balanceOf(recipient), 10000);
        assertEq(token.balanceOf(recipient), handler.gRecipientReceived());
        assertEq(token.balanceOf(attacker), 0);
        assertEq(token.balanceOf(victim), 1000);
    }

    function invariant_ethConservation() public view {
        assertEq(address(account).balance + address(target).balance, 100 ether);
    }

    function invariant_noBadOrMissedSuccess() public view {
        assertEq(handler.badSuccess(), 0);
        assertEq(handler.missedSuccess(), 0);
    }

    // ---- A: parameter-level policy ----

    function test_A_legacyEthCapDoesNotBindTokens() public {
        LegacySessionAccountV2 legacy = new LegacySessionAccountV2(owner, 0);
        token.mint(address(legacy), 5000);
        vm.prank(owner);
        legacy.grant(key, block.timestamp + 1 days, 0, address(token), TRANSFER_SEL); // ETH cap zero
        vm.prank(key);
        legacy.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(TRANSFER_SEL, attacker, 5000));
        assertEq(token.balanceOf(attacker), 5000); // every token, zero ETH spent
        (,,, uint256 spent) = legacy.policies(key);
        assertEq(spent, 0);
    }

    function test_A_legacyApproveHandsDrainToSpender() public {
        LegacySessionAccountV2 legacy = new LegacySessionAccountV2(owner, 0);
        token.mint(address(legacy), 5000);
        vm.prank(owner);
        legacy.grant(key, block.timestamp + 1 days, 1 ether, address(token), APPROVE_SEL);
        vm.prank(key);
        legacy.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(APPROVE_SEL, attacker, 5000));
        vm.prank(attacker);
        token.transferFrom(address(legacy), attacker, 5000);
        assertEq(token.balanceOf(attacker), 5000);
    }

    function test_A_v2RecipientPerCallAndCumulative() public {
        _grantStandard(block.timestamp + 1 days, 1 ether, 300, 0);
        vm.startPrank(key);
        vm.expectRevert(SessionKeyAccountV2.RecipientNotAllowed.selector);
        account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(TRANSFER_SEL, attacker, 1));
        vm.expectRevert(SessionKeyAccountV2.AmountTooLarge.selector);
        account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(TRANSFER_SEL, recipient, 201));
        account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(TRANSFER_SEL, recipient, 200));
        account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(TRANSFER_SEL, recipient, 100));
        vm.expectRevert(SessionKeyAccountV2.TokenCapExceeded.selector);
        account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(TRANSFER_SEL, recipient, 1));
        vm.stopPrank();
        assertEq(token.balanceOf(recipient), 300);
        assertEq(account.tokenSpentOf(key, address(token)), 300);
    }

    function test_A_unknownSelectorAndMalformedDefaultDeny() public {
        _grantStandard(block.timestamp + 1 days, 1 ether, 300, 0);
        vm.startPrank(key);
        vm.expectRevert(SessionKeyAccountV2.UnknownSelectorOrTarget.selector);
        account.executeAsSessionKey(
            address(token), 0, abi.encodeWithSelector(MockERC20V2.increaseAllowance.selector, attacker, 10000)
        );
        vm.expectRevert(SessionKeyAccountV2.MalformedCalldata.selector);
        account.executeAsSessionKey(address(token), 0, abi.encodePacked(TRANSFER_SEL, recipient));
        vm.expectRevert(SessionKeyAccountV2.MalformedCalldata.selector);
        account.executeAsSessionKey(
            address(token), 0, abi.encodePacked(TRANSFER_SEL, recipient, uint256(1), uint256(2))
        );
        vm.expectRevert(SessionKeyAccountV2.MalformedCalldata.selector);
        account.executeAsSessionKey(address(target), 0, hex"a905");
        vm.stopPrank();
        assertEq(token.allowance(address(account), attacker), 0);
    }

    function test_A_approveReservesCumulativeBudget() public {
        _grantStandard(block.timestamp + 1 days, 1 ether, 300, 0);
        vm.startPrank(key);
        account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(APPROVE_SEL, spender, 200));
        // second approve would reserve 200 more: 400 > 300 cumulative
        vm.expectRevert(SessionKeyAccountV2.TokenCapExceeded.selector);
        account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(APPROVE_SEL, spender, 200));
        account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(APPROVE_SEL, spender, 100));
        vm.stopPrank();
        // spender pull is bounded by the last (overwriting) allowance,
        // and total reserved spend never exceeded the cap
        vm.prank(spender);
        token.transferFrom(address(account), spender, 100);
        assertEq(token.balanceOf(spender), 100);
        assertEq(account.tokenSpentOf(key, address(token)), 300);
    }

    function test_A_transferFromSourceMustBeAccount() public {
        // victim approved the account (e.g. as a router); recipient and
        // amount are inside policy, source is the leak
        vm.prank(victim);
        token.approve(address(account), 1000);
        _grantStandard(block.timestamp + 1 days, 1 ether, 300, 0);
        vm.prank(key);
        vm.expectRevert(SessionKeyAccountV2.SourceNotAccount.selector);
        account.executeAsSessionKey(
            address(token), 0, abi.encodeWithSelector(TRANSFER_FROM_SEL, victim, recipient, 200)
        );
        assertEq(token.balanceOf(victim), 1000);
    }

    function testFuzz_A_paramDecodePrediction(uint256 amount, bool goodDest, bool useApprove) public {
        amount = bound(amount, 0, 1000);
        _grantStandard(block.timestamp + 1 days, 1 ether, 300, 0);
        // approve rule recipient is spender, transfer rule is recipient
        address dest = useApprove ? (goodDest ? spender : attacker) : (goodDest ? recipient : attacker);
        bytes4 sel = useApprove ? APPROVE_SEL : TRANSFER_SEL;
        bool expectOk = amount <= 200 && amount <= 300 && goodDest;
        vm.prank(key);
        try account.executeAsSessionKey(address(token), 0, abi.encodeWithSelector(sel, dest, amount)) {
            assertTrue(expectOk);
            assertEq(account.tokenSpentOf(key, address(token)), amount);
        } catch {
            assertFalse(expectOk);
            assertEq(account.tokenSpentOf(key, address(token)), 0);
        }
    }

    // ---- B: failure probes and off-chain side effects ----

    function test_B_pureRevertRollsBackStateAndBudget() public {
        _grantStandard(block.timestamp + 1 days, 5 ether, 300, 0);
        vm.prank(key);
        vm.expectRevert(SessionKeyAccountV2.CallFailed.selector);
        account.executeAsSessionKey(address(target), 2 ether, abi.encodeWithSelector(MockTargetV2.boom.selector));
        assertEq(target.writesBeforeRevert(), 0); // on-chain upper bound zero
        assertEq(account.ethSpentOf(key), 0);
        assertEq(address(target).balance, 0);
    }

    function test_B_oracleProbesFreeUnderStrictWrapper() public {
        OracleTargetV2 oracle = new OracleTargetV2(424242);
        SessionKeyAccountV2.RuleInput[] memory rules = new SessionKeyAccountV2.RuleInput[](1);
        rules[0] = SessionKeyAccountV2.RuleInput(
            address(oracle), OracleTargetV2.probeSecret.selector, address(oracle), 0, true
        );
        SessionKeyAccountV2.TokenCapInput[] memory caps = new SessionKeyAccountV2.TokenCapInput[](0);
        vm.prank(owner);
        account.grant(key, block.timestamp + 1 days, 1 ether, 0, 0, 0, rules, caps);
        // binary search leaks the secret; every failed probe is free
        uint256 lo = 0;
        uint256 hi = 1_000_000;
        for (uint256 i = 0; i < 20; i++) {
            uint256 mid = (lo + hi) / 2;
            vm.prank(key);
            try account.executeAsSessionKey(
                address(oracle), 0, abi.encodeWithSelector(OracleTargetV2.probeSecret.selector, mid)
            ) {
                hi = mid;
            } catch {
                lo = mid + 1;
            }
        }
        assertEq(lo, 424242); // secret recovered from success/fail bits
        assertEq(account.ethSpentOf(key), 0);
    }

    function test_B_failureChargePersistsAndRateLimits() public {
        _grantFull(block.timestamp + 1 days, 5 ether, 300, 0, 0.1 ether, 3);
        for (uint256 i = 0; i < 3; i++) {
            vm.prank(key);
            bool ok = account.executeWithFailureCharge(
                address(target), 1 ether, abi.encodeWithSelector(MockTargetV2.boom.selector)
            );
            assertFalse(ok);
        }
        assertEq(account.failCountOf(key), 3);
        assertEq(account.ethSpentOf(key), 0.3 ether); // fees kept, spend refunded
        assertEq(address(target).balance, 0);
        // fourth probe is blocked BEFORE the target runs
        vm.prank(key);
        vm.expectRevert(SessionKeyAccountV2.FailureBudgetExhausted.selector);
        account.executeWithFailureCharge(address(target), 1 ether, abi.encodeWithSelector(MockTargetV2.boom.selector));
    }

    function test_B_offchainWatcherPaysDespiteRevert() public {
        OffchainTargetV2 off = new OffchainTargetV2();
        SessionKeyAccountV2.RuleInput[] memory rules = new SessionKeyAccountV2.RuleInput[](1);
        rules[0] = SessionKeyAccountV2.RuleInput(address(off), OffchainTargetV2.trigger.selector, address(off), 0, true);
        SessionKeyAccountV2.TokenCapInput[] memory caps = new SessionKeyAccountV2.TokenCapInput[](0);
        vm.prank(owner);
        account.grant(key, block.timestamp + 1 days, 1 ether, 0, 0.001 ether, 100, rules, caps);
        vm.prank(key);
        bool ok = account.executeWithFailureCharge(
            address(off), 0, abi.encodeWithSelector(OffchainTargetV2.trigger.selector)
        );
        assertFalse(ok);
        assertEq(off.onchainFlag(), 0); // on-chain: nothing happened
        // harness model of the off-chain watcher that saw the attempt
        // and released an irreversible payout worth far more than the fee
        uint256 offchainPayout = 50 ether;
        assertEq(account.ethSpentOf(key), 0.001 ether); // fee charged
        assertGt(offchainPayout, account.ethSpentOf(key) * 1000); // fee does not bound it
    }

    function test_B_offchainUnsafeRuleDenied() public {
        _grantStandard(block.timestamp + 1 days, 5 ether, 300, 0);
        vm.prank(key);
        vm.expectRevert(SessionKeyAccountV2.OffchainUnsafe.selector);
        account.executeAsSessionKey(address(target), 0, abi.encodeWithSelector(MockTargetV2.restricted.selector));
    }

    // ---- C: periodic refresh and epoch binding ----

    function test_C_alignedRefreshIsRateCap() public {
        _grantStandard(block.timestamp + 10000, 1 ether, 0, 100);
        uint256 total = 0;
        for (uint256 i = 0; i < 3; i++) {
            vm.prank(key);
            account.executeAsSessionKey(address(target), 1 ether, abi.encodeWithSelector(MockTargetV2.ping.selector));
            total += 1 ether;
            vm.warp(block.timestamp + 100);
        }
        assertEq(total, 3 ether); // cap per period, indefinitely
    }

    function test_C_phaseBoundaryBreaksCeilBound() public {
        uint256 t0 = block.timestamp;
        _grantStandard(t0 + 10000, 1 ether, 0, 100);
        vm.warp(t0 + 99);
        vm.prank(key);
        account.executeAsSessionKey(address(target), 1 ether, abi.encodeWithSelector(MockTargetV2.ping.selector));
        vm.warp(t0 + 101); // 2 seconds later, next period
        vm.prank(key);
        account.executeAsSessionKey(address(target), 1 ether, abi.encodeWithSelector(MockTargetV2.ping.selector));
        // extracted 2*cap over H=2, T=100: cap*ceil(2/100)=cap is FALSE,
        // corrected cap*(ceil(2/100)+1)=2*cap holds exactly
        assertEq(address(target).balance, 2 ether);
        assertEq(account.maxPeriodsTouched(2, 100), 2);
        assertEq(account.maxPeriodsTouched(0, 100), 1);
        assertEq(account.maxPeriodsTouched(100, 100), 2);
        assertEq(account.maxPeriodsTouched(200, 100), 3);
    }

    function test_C_unusedCapDoesNotRollOver() public {
        uint256 t0 = block.timestamp;
        _grantStandard(t0 + 10000, 1 ether, 0, 100);
        vm.warp(t0 + 350); // three idle periods
        vm.prank(key);
        account.executeAsSessionKey(address(target), 1 ether, abi.encodeWithSelector(MockTargetV2.ping.selector));
        vm.prank(key);
        vm.expectRevert(SessionKeyAccountV2.EthCapExceeded.selector);
        account.executeAsSessionKey(address(target), 1, abi.encodeWithSelector(MockTargetV2.ping.selector));
    }

    function testFuzz_C_rateBoundArithmetic(uint256 phase, uint256 horizon, uint256 period) public view {
        period = bound(period, 1, 100000);
        phase = bound(phase, 0, 100000);
        horizon = bound(horizon, 0, 100000);
        uint256 touched = (phase + horizon) / period - phase / period + 1;
        assertLe(touched, account.maxPeriodsTouched(horizon, period));
        // aligned start (phase 0) touches exactly floor(H/T)+1 periods,
        // one fewer than the arbitrary-phase bound when H % T == 0, H > 0
        uint256 aligned = horizon / period + 1;
        assertLe(aligned, account.maxPeriodsTouched(horizon, period));
    }

    function test_C_epochBindingKillsInFlightOp() public {
        _grantStandard(block.timestamp + 1 days, 5 ether, 300, 0);
        bytes memory data = abi.encodeWithSelector(MockTargetV2.ping.selector);
        (SessionKeyAccountV2.ValidatedOp memory op,) = account.validateOp(key, address(target), 1 ether, data, 7);
        // owner replaces with an IDENTICAL policy: key active, same caps
        _grantStandard(block.timestamp + 1 days, 5 ether, 300, 0);
        vm.prank(entryPoint);
        vm.expectRevert(SessionKeyAccountV2.EpochMismatch.selector);
        account.executeValidated(op, data);
        // revoke + re-grant also cannot revive it
        vm.prank(owner);
        account.revoke(key);
        _grantStandard(block.timestamp + 1 days, 5 ether, 300, 0);
        vm.prank(entryPoint);
        vm.expectRevert(SessionKeyAccountV2.EpochMismatch.selector);
        account.executeValidated(op, data);
    }

    // ---- D: validate/execute separation ----

    function test_D_legacyValidateThenRevokeStillExecutes() public {
        LegacySessionAccountV2 legacy = new LegacySessionAccountV2(owner, 0);
        vm.deal(address(legacy), 10 ether);
        vm.prank(owner);
        legacy.grant(key, block.timestamp + 100, 5 ether, address(target), MockTargetV2.ping.selector);
        legacy.validateAndStore(key, address(target), 2 ether, abi.encodeWithSelector(MockTargetV2.ping.selector));
        vm.prank(owner);
        legacy.revoke(key);
        vm.warp(block.timestamp + 1000); // also expired by now
        bool ok = legacy.executeStored(); // no recheck: still pays
        assertTrue(ok);
        assertEq(address(target).balance, 2 ether);
    }

    function test_D_legacyPreDeductBurnsFailedOpBudget() public {
        LegacySessionAccountV2 legacy = new LegacySessionAccountV2(owner, 1);
        vm.deal(address(legacy), 10 ether);
        vm.prank(owner);
        legacy.grant(key, block.timestamp + 1 days, 5 ether, address(target), MockTargetV2.boom.selector);
        legacy.validateAndStore(key, address(target), 2 ether, abi.encodeWithSelector(MockTargetV2.boom.selector));
        bool ok = legacy.executeStored();
        assertFalse(ok);
        (,,, uint256 spent) = legacy.policies(key);
        assertEq(spent, 2 ether); // burned although execution failed
    }

    function test_D_v2RechecksRevokeAndExpiry() public {
        _grantStandard(block.timestamp + 100, 5 ether, 300, 0);
        bytes memory data = abi.encodeWithSelector(MockTargetV2.ping.selector);
        (SessionKeyAccountV2.ValidatedOp memory op1,) = account.validateOp(key, address(target), 1 ether, data, 1);
        vm.prank(owner);
        account.revoke(key);
        vm.prank(entryPoint);
        vm.expectRevert(SessionKeyAccountV2.KeyNotActive.selector);
        account.executeValidated(op1, data);

        _grantStandard(block.timestamp + 100, 5 ether, 300, 0);
        (SessionKeyAccountV2.ValidatedOp memory op2,) = account.validateOp(key, address(target), 1 ether, data, 2);
        vm.warp(block.timestamp + 101);
        vm.prank(entryPoint);
        vm.expectRevert(SessionKeyAccountV2.KeyExpired.selector);
        account.executeValidated(op2, data);
        assertEq(address(target).balance, 0);
    }

    function test_D_manyValidatedOpsSumBoundedAtExecution() public {
        _grantStandard(block.timestamp + 1 days, 3 ether, 300, 0);
        bytes memory data = abi.encodeWithSelector(MockTargetV2.ping.selector);
        SessionKeyAccountV2.ValidatedOp[5] memory ops;
        for (uint256 i = 0; i < 5; i++) {
            // each validates against the same unspent 3 ether cap;
            // per-call rule caps value at 2 ether, use 1 ether each
            (ops[i],) = account.validateOp(key, address(target), 1 ether, data, 100 + i);
        }
        uint256 executed = 0;
        for (uint256 i = 0; i < 5; i++) {
            vm.prank(entryPoint);
            try account.executeValidated(ops[i], data) {
                executed += 1;
            } catch {}
        }
        assertEq(executed, 3); // atomic execution-time deduction binds
        assertEq(address(target).balance, 3 ether);
        assertEq(account.ethSpentOf(key), 3 ether);
    }

    function test_D_validateDoesNotDeductOrBurnOnFailure() public {
        _grantStandard(block.timestamp + 1 days, 5 ether, 300, 0);
        bytes memory data = abi.encodeWithSelector(MockTargetV2.boom.selector);
        (SessionKeyAccountV2.ValidatedOp memory op,) = account.validateOp(key, address(target), 2 ether, data, 9);
        assertEq(account.ethSpentOf(key), 0); // validation deducted nothing
        vm.prank(entryPoint);
        vm.expectRevert(SessionKeyAccountV2.CallFailed.selector);
        account.executeValidated(op, data);
        assertEq(account.ethSpentOf(key), 0); // failed execution burned nothing
    }

    function test_D_nonceReplayRejected() public {
        _grantStandard(block.timestamp + 1 days, 5 ether, 300, 0);
        bytes memory data = abi.encodeWithSelector(MockTargetV2.ping.selector);
        (SessionKeyAccountV2.ValidatedOp memory op,) = account.validateOp(key, address(target), 1 ether, data, 42);
        vm.prank(entryPoint);
        account.executeValidated(op, data);
        // re-validating the same nonce does not resurrect execution
        (SessionKeyAccountV2.ValidatedOp memory op2,) = account.validateOp(key, address(target), 1 ether, data, 42);
        vm.prank(entryPoint);
        vm.expectRevert(SessionKeyAccountV2.NonceUsed.selector);
        account.executeValidated(op2, data);
    }

    function test_D_validUntilZeroIsInfiniteInPacking() public {
        assertEq(account.legacyValidUntil(0), type(uint48).max);
        uint256 packed = uint256(12345) << 160;
        assertEq(account.legacyValidUntil(packed), 12345);
        // V2 grant refuses zero outright instead of inheriting infinity
        SessionKeyAccountV2.RuleInput[] memory rules = new SessionKeyAccountV2.RuleInput[](0);
        SessionKeyAccountV2.TokenCapInput[] memory caps = new SessionKeyAccountV2.TokenCapInput[](0);
        vm.prank(owner);
        vm.expectRevert(SessionKeyAccountV2.BadValidUntil.selector);
        account.grant(key, 0, 1 ether, 0, 0, 0, rules, caps);
    }

    function testFuzz_D_packingRoundTrip(uint48 validUntil) public view {
        vm.assume(validUntil != 0);
        uint256 packed = uint256(validUntil) << 160;
        assertEq(account.legacyValidUntil(packed), validUntil);
    }

    function test_D_paymasterExternalisesProbeCost() public {
        PaymasterMockV2 pm = new PaymasterMockV2(1 ether);
        _grantFull(block.timestamp + 1 days, 5 ether, 300, 0, 0.1 ether, 100);
        for (uint256 i = 0; i < 10; i++) {
            pm.sponsor(0.01 ether); // gas paid by paymaster per op
            vm.prank(key);
            bool ok = account.executeWithFailureCharge(
                address(target), 0, abi.encodeWithSelector(MockTargetV2.boom.selector)
            );
            assertFalse(ok);
        }
        assertEq(pm.sponsoredOps(), 10);
        assertEq(pm.budget(), 0.9 ether);
        assertEq(pm.attackerPaid(), 0); // free to attacker, not to system
        assertEq(account.ethSpentOf(key), 1 ether); // failure fees still bind
    }
}
