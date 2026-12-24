// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @notice ERC-4337 paymaster sponsorship accounting, V2 after
///         adversarial review: points A-D as executable fixtures.
///         Every number re-verified locally; the V1
///         quantifier that was wrong is corrected, the rest is
///         confirmed inside the fixture model.
/// @dev LOCAL RE-VERIFICATION / MODEL-VARIANT BOUNDARY (read first):
///      This repo contains no official EntryPoint, so production
///      semantics CANNOT be verified locally. The v0.6/v0.7
///      postOp and penalty behaviours below are encoded exactly
///      as specified for each version and are MODEL VARIANTS, not
///      proofs about the deployed EntryPoint. Likewise ERC-7562
///      storage/stake rules, bundler simulation cost and the
///      reputation system (opsSeen/opsIncluded throttling) have
///      no on-chain fixture here: "validation rejection is free"
///      is pinned only as zero deposit charge; system-level cost
///      is explicitly out of model. What IS proven locally is
///      the accounting arithmetic of each variant.
/// (0) DEDUCTION ORDER -- the first assertion to go false when
///     transplanting V1. V1: check deposit -> validatePaymaster
///     -> deduct prefund. Production order (v0.6.0/v0.7.0): check balance
///     -> deduct prefund -> validate; validation failure reverts
///     the whole bundle and undoes the pre-deduction. Local
///     re-verification: final balances after success AND after
///     failure are identical under both orders (rollback makes
///     the failure case net-zero, reserves included). The ONLY
///     observable difference inside the model is what validate
///     itself sees: deposit already reduced by prefund under
///     production order, still whole under V1 order. Any PM
///     logic reading its own deposit in validate, or assuming
///     prefund is still spendable there, breaks first.
/// (A) CAP QUANTIFIER -- CORRECTION to the V1 wording. With
///     remaining cap R, per-op prefund m_i and real charge c_i,
///     validation (no reserve) only gives m_i <= R, hence
///     0 <= c_i <= m_i <= R, new spend <= N*R and excess over
///     cap <= (N-1)*R. "N-fold" is a TIGHT UPPER BOUND, not an
///     identity: V1's fuzz hit exactly N-fold only because it
///     chose the corner c_i = m_i = R for every op. Counterexample pinned below: R=10, m1=m2=10, c1=c2=6,
///     total 12, not 20; excess 2 < (2-1)*10. Tightness: all
///     c_i = m_i = R attains N*R / excess (N-1)*R exactly.
///     SUFFICIENCY: forcing one op per sender per bundle is
///     sufficient for the cap across bundles PROVIDED spent
///     never underestimates historical real charges (induction:
///     validate spent+m <= cap, charge c <= m, postOp records
///     c, so spent stays <= cap). It is an EntryPoint/bundler
///     bundle rule, not something a single PM validate call can
///     enforce (it cannot see the bundle). If spent under-
///     records (see B), one-per-bundle stops being sufficient:
///     pinned below, 6+6=12 > cap 10 across two bundles.
/// (B) postOp LEAK. Version variants: v0.6 ordinary revert ->
///     execution undone -> recall with postOpReverted -> second
///     failure AA50 reverts the whole bundle. v0.7 first revert
///     -> execution undone -> EntryPoint settles internally,
///     still charges the PM, no second external call; empty
///     context skips the callback entirely. In every settling
///     variant the charge is fixed by EntryPoint metering:
///     burning gas in postOp or writing junk storage cannot
///     lower it, and the PM extracts nothing beyond the normal
///     prefund-charge refund (deposit decrease == bundler
///     earned == charge). The leak is in the PM's OWN books:
///     deposit charged c_i while spent never increases.
///     Per-op under-record is exactly c_i when nothing is
///     recorded (no-record, empty context, v0.7 revert-always),
///     so the leak bound is c_i, attained. Recording only the
///     postOp argument leaks charge-arg (callback + penalty,
///     see C); recording arg+allowance leaks only the part of
///     callback+penalty above the allowance. Relative to the
///     V1 fixture penalty, v0.6 zero-penalty saves exactly
///     (maxCost-actual)/10 on the same pre-penalty cost, and
///     that saving is a smaller charge, not an extractable
///     credit.
/// (C) FEE FORMULAS (model variants, taken literally). Gas
///     params a=preVerification, b=account validation,
///     c=execution limit, d=PM validation limit, e=PM callback
///     limit; pMax=max price, p=actual UserOp price, g=metered
///     gas before penalty (execution + callback actuals).
///     prefund = (a+b+c+d+e)*pMax in both versions.
///     v0.6 penalty = 0. v0.7 penalty gas =
///     floor(max(0, c+d-g)/10), merged over c+d with NO 40000
///     threshold (unused 15 already penalties 1 gas; unused 9
///     penalties 0 only by integer floor). The postOp argument
///     actualGasCost excludes this callback and the penalty;
///     final settlement includes both, so charge-arg =
///     callbackCost + penalty*p when uncapped. Raising only
///     a/b/e raises prefund by the full delta*pMax and leaves
///     the penalty untouched; raising c or d raises the penalty
///     base. OVER-PREFUND: v0.6 final cost above prefund is
///     AA51, whole bundle reverts, nobody charged. v0.7 real
///     charge = min(actual, prefund): the op fails, the whole
///     prefund is taken, shortfall actual-prefund is borne by
///     the bundler (modelled as bundlerShortfall, never billed
///     to the PM deposit beyond prefund).
/// (D) DEPOSIT DRAIN. Deposit withdraws instantly and in full,
///     no protocol slash: a sponsored op that would have passed
///     (deposit >= prefund, cap ok) fails AA31 after the drain,
///     zero charge, and revives if the deposit is refilled to
///     at least prefund (threshold exact: prefund-1 fails,
///     prefund succeeds). Stake never covers prefund and only
///     leaves after unlock+delay, boundary inclusive. In-model
///     griefing accounting: PM recovers the full deposit, stake
///     untouched, bundler earns 0, sender gets nothing; the
///     PM's costs (withdraw gas, capital, reputation) and the
///     bundler's simulation/reverted-bundle gas are outside
///     this fixture, which is exactly why "validation rejection
///     is free" is false at system level while true as a
///     deposit-charge statement.
/// @dev All mocks renamed *V2 so this file coexists with V1 in
///      one test directory. Single file, zero placeholders,
///      same imports as V1.

enum PostOpModeV2 {
    OpSucceeded,
    OpReverted,
    PostOpReverted
}

enum EpVersionV2 {
    FixtureV1, // V1: charge = actual + (prefund-actual)/10, cap prefund
    V06, // zero penalty; postOpReverted recall; AA51 over prefund
    V07 // merged penalty; internal settle; min(actual, prefund)
}

enum DeductOrderV2 {
    ValidateThenDeduct, // V1 order
    DeductThenValidate // production order
}

struct UserOpV2 {
    address sender;
    uint256 prefund; // requiredPrefund / maxCost
    uint256 actualCost; // pre-penalty final cost incl. callback, wei
    uint256 execLimit; // c, gas
    uint256 pmValidLimit; // d, gas
    uint256 meteredGas; // g, gas before penalty
    uint256 price; // p, wei per gas
    uint256 callbackCost; // callback part of actualCost, wei
    uint256 callbackGas; // callback part of meteredGas, gas
    bool execSucceeds;
    bool sigOk;
    uint48 validAfter;
    uint48 validUntil;
}

contract MockEntryPointV2 {
    struct DepositInfo {
        uint256 deposit;
        uint256 stake;
        uint256 unstakeTime;
        uint32 unstakeDelay;
    }

    mapping(address => DepositInfo) public info;
    uint256 public bundlerEarned;
    uint256 public bundlerShortfall; // v0.7 actual above prefund
    uint256 public validateAttempts;
    uint256 public postOpAttempts;
    uint256 public postOpSkipped;

    EpVersionV2 public version;
    DeductOrderV2 public order;
    bool public onePerSenderPerBundle;

    function setVersion(EpVersionV2 v) external {
        version = v;
    }

    function setOrder(DeductOrderV2 o) external {
        order = o;
    }

    function setOnePerSender(bool b) external {
        onePerSenderPerBundle = b;
    }

    function depositOf(address pm) external view returns (uint256) {
        return info[pm].deposit;
    }

    function depositTo(address pm) external payable {
        info[pm].deposit += msg.value;
    }

    function withdrawDepositTo(address pm, address to, uint256 amount) external {
        require(msg.sender == pm, "only pm");
        require(info[pm].deposit >= amount, "deposit short");
        info[pm].deposit -= amount;
        (bool ok,) = to.call{value: amount}("");
        require(ok, "pay failed");
    }

    function addStake(address pm, uint32 delay) external payable {
        require(msg.sender == pm, "only pm");
        info[pm].stake += msg.value;
        info[pm].unstakeDelay = delay;
        info[pm].unstakeTime = 0;
    }

    function unlockStake(address pm) external {
        require(msg.sender == pm, "only pm");
        require(info[pm].stake > 0, "no stake");
        info[pm].unstakeTime = block.timestamp + info[pm].unstakeDelay;
    }

    function withdrawStake(address pm, address to) external {
        require(msg.sender == pm, "only pm");
        require(info[pm].unstakeTime != 0, "not unlocking");
        require(block.timestamp >= info[pm].unstakeTime, "still locked");
        uint256 amount = info[pm].stake;
        info[pm].stake = 0;
        info[pm].unstakeTime = 0;
        (bool ok,) = to.call{value: amount}("");
        require(ok, "pay failed");
    }

    // ---- pure fee formulas (C), literal model variants ----

    function prefundOf(uint256 a, uint256 b, uint256 c, uint256 d, uint256 e, uint256 pMax)
        public
        pure
        returns (uint256)
    {
        return (a + b + c + d + e) * pMax;
    }

    function penaltyGasV06() public pure returns (uint256) {
        return 0;
    }

    /// @notice Merged over execution + PM-validation limits, no
    ///         40000 threshold, integer floor.
    function penaltyGasV07(uint256 c, uint256 d, uint256 g) public pure returns (uint256) {
        uint256 base = c + d;
        if (base <= g) return 0;
        return (base - g) / 10;
    }

    function rawChargeV07(uint256 c, uint256 d, uint256 g, uint256 p) public pure returns (uint256) {
        return (g + penaltyGasV07(c, d, g)) * p;
    }

    /// @notice v0.7 over-prefund: charge = min(actual, prefund).
    function chargeV07(uint256 c, uint256 d, uint256 g, uint256 p, uint256 prefund)
        public
        pure
        returns (uint256 charge, uint256 shortfall)
    {
        uint256 raw = rawChargeV07(c, d, g, p);
        charge = raw < prefund ? raw : prefund;
        shortfall = raw - charge;
    }

    /// @notice postOp argument excludes this callback and penalty.
    function postOpArgV07(uint256 g, uint256 callbackGas, uint256 p) public pure returns (uint256) {
        if (g <= callbackGas) return 0;
        return (g - callbackGas) * p;
    }

    function chargeOf(UserOpV2 calldata op)
        public
        view
        returns (uint256 charge, uint256 shortfall, uint256 postOpArg, bool aa51)
    {
        if (version == EpVersionV2.FixtureV1) {
            charge = op.actualCost >= op.prefund
                ? op.prefund
                : op.actualCost + (op.prefund - op.actualCost) / 10;
            postOpArg = charge; // V1 passed the full charge
        } else if (version == EpVersionV2.V06) {
            if (op.actualCost > op.prefund) return (0, 0, 0, true);
            charge = op.actualCost; // zero penalty
            postOpArg = op.actualCost > op.callbackCost ? op.actualCost - op.callbackCost : 0;
        } else {
            (charge, shortfall) = chargeV07(op.execLimit, op.pmValidLimit, op.meteredGas, op.price, op.prefund);
            postOpArg = postOpArgV07(op.meteredGas, op.callbackGas, op.price);
        }
    }

    function handleOps(address pm, UserOpV2[] calldata ops) external returns (bool[] memory outcomes) {
        uint256 n = ops.length;
        if (onePerSenderPerBundle) {
            for (uint256 i = 0; i < n; i++) {
                for (uint256 j = i + 1; j < n; j++) {
                    require(ops[i].sender != ops[j].sender, "one per sender");
                }
            }
        }
        bytes[] memory contexts = new bytes[](n);
        // Validation phase for the whole bundle first.
        for (uint256 i = 0; i < n; i++) {
            require(info[pm].deposit >= ops[i].prefund, "AA31 deposit too low");
            bool deducted = false;
            if (order == DeductOrderV2.DeductThenValidate) {
                info[pm].deposit -= ops[i].prefund;
                deducted = true;
            }
            validateAttempts++;
            (bytes memory ctx, bool ok) = MockPaymasterV2(payable(pm)).validatePaymasterUserOp(ops[i]);
            require(ok, "AA34 signature/time/cap");
            contexts[i] = ctx;
            if (!deducted) info[pm].deposit -= ops[i].prefund;
        }
        // Execution + settlement phase.
        outcomes = new bool[](n);
        for (uint256 i = 0; i < n; i++) {
            (uint256 charge, uint256 shortfall, uint256 arg, bool aa51) = chargeOf(ops[i]);
            require(!aa51, "AA51 prefund short");
            PostOpModeV2 mode = ops[i].execSucceeds ? PostOpModeV2.OpSucceeded : PostOpModeV2.OpReverted;
            bool accepted = true;
            if (version == EpVersionV2.V07 && contexts[i].length == 0) {
                postOpSkipped++; // empty context: no callback, still charged
            } else {
                postOpAttempts++;
                try MockPaymasterV2(payable(pm)).postOp(mode, contexts[i], arg) {}
                catch {
                    accepted = false;
                    if (version == EpVersionV2.V07) {
                        // Internal settlement: still charge, no recall.
                    } else {
                        // v0.6 / fixture: recall; a second revert
                        // (AA50 in production) kills the bundle.
                        postOpAttempts++;
                        MockPaymasterV2(payable(pm)).postOp(PostOpModeV2.PostOpReverted, contexts[i], arg);
                    }
                }
            }
            outcomes[i] = accepted && ops[i].execSucceeds && shortfall == 0;
            info[pm].deposit += ops[i].prefund - charge;
            bundlerEarned += charge;
            bundlerShortfall += shortfall;
        }
    }
}

contract MockPaymasterV2 {
    enum PostOpBehavior {
        Ok,
        RevertOnce,
        RevertAlways,
        WasteGas // burn gas + junk write, then record normally
    }

    enum RecordMode {
        ArgOnly, // spent += postOp argument (under-records, see C)
        None, // spent never increases (leak = c_i, see B)
        ArgPlusAllowance // spent += arg + callbackAllowance (estimate)
    }

    MockEntryPointV2 public immutable ep;
    address public owner;
    address public operator;
    uint256 public capPerSender;
    bool public reserveInValidate;
    bool public emptyContext;
    PostOpBehavior public behavior;
    RecordMode public recordMode;
    uint256 public callbackAllowance;

    mapping(address => uint256) public spent;
    mapping(address => uint256) public reserved;
    uint256 public postOpCalls; // successful entries only (reverts roll back)
    uint256 public depositSeenInValidate;
    uint256 public junk;

    constructor(MockEntryPointV2 ep_, uint256 cap_) {
        ep = ep_;
        owner = msg.sender;
        capPerSender = cap_;
    }

    modifier onlyOwnerOrOperator() {
        require(msg.sender == owner || msg.sender == operator, "only owner");
        _;
    }

    function setOperator(address h) external {
        require(msg.sender == owner, "only owner");
        operator = h;
    }

    function setBehavior(PostOpBehavior b) external onlyOwnerOrOperator {
        behavior = b;
    }

    function setReserve(bool r) external onlyOwnerOrOperator {
        reserveInValidate = r;
    }

    function setEmptyContext(bool b) external onlyOwnerOrOperator {
        emptyContext = b;
    }

    function setRecordMode(RecordMode m, uint256 allowance) external onlyOwnerOrOperator {
        recordMode = m;
        callbackAllowance = allowance;
    }

    function fundDeposit() external payable {
        ep.depositTo{value: msg.value}(address(this));
    }

    function withdrawDeposit(address to, uint256 amount) external onlyOwnerOrOperator {
        ep.withdrawDepositTo(address(this), to, amount);
    }

    function addStake(uint32 delay) external payable {
        ep.addStake{value: msg.value}(address(this), delay);
    }

    function unlockStake() external onlyOwnerOrOperator {
        ep.unlockStake(address(this));
    }

    function withdrawStake(address to) external onlyOwnerOrOperator {
        ep.withdrawStake(address(this), to);
    }

    function validatePaymasterUserOp(UserOpV2 calldata op) external returns (bytes memory context, bool ok) {
        require(msg.sender == address(ep), "only entrypoint");
        depositSeenInValidate = ep.depositOf(address(this));
        if (!op.sigOk) return ("", false);
        if (block.timestamp < op.validAfter || block.timestamp > op.validUntil) return ("", false);
        if (spent[op.sender] + reserved[op.sender] + op.prefund > capPerSender) return ("", false);
        if (reserveInValidate) reserved[op.sender] += op.prefund;
        if (emptyContext) return ("", true);
        return (abi.encode(op.sender, op.prefund), true);
    }

    function postOp(PostOpModeV2 mode, bytes calldata context, uint256 actualGasCost) external {
        require(msg.sender == address(ep), "only entrypoint");
        if (behavior == PostOpBehavior.RevertAlways) revert("postOp always");
        if (behavior == PostOpBehavior.RevertOnce && mode != PostOpModeV2.PostOpReverted) {
            revert("postOp once");
        }
        if (behavior == PostOpBehavior.WasteGas) {
            uint256 x = junk;
            for (uint256 i = 0; i < 200; i++) {
                x = uint256(keccak256(abi.encode(x, i)));
            }
            junk = x;
        }
        postOpCalls++;
        if (context.length == 0) return; // nothing to book against
        (address sender, uint256 prefund) = abi.decode(context, (address, uint256));
        if (reserveInValidate) reserved[sender] -= prefund;
        if (recordMode == RecordMode.ArgOnly) {
            spent[sender] += actualGasCost;
        } else if (recordMode == RecordMode.ArgPlusAllowance) {
            spent[sender] += actualGasCost + callbackAllowance;
        }
        // RecordMode.None: deposit was charged, spent is not.
    }

    receive() external payable {}
}

contract PaymasterHandlerV2 is Test {
    MockEntryPointV2 public ep;
    MockPaymasterV2 public pm;
    address[] public senders;

    uint256 public gDeposit;
    uint256 public gStake;
    uint256 public gFunded;
    uint256 public gWithdrawn;
    uint256 public gCharged;
    mapping(address => uint256) public gSpent;
    uint256 public badSuccess;
    uint256 public badFailure;

    constructor(MockEntryPointV2 ep_, MockPaymasterV2 pm_) {
        ep = ep_;
        pm = pm_;
        senders.push(makeAddr("alice"));
        senders.push(makeAddr("bob"));
        senders.push(makeAddr("carol"));
        vm.deal(address(this), 100000 ether);
    }

    // Handler config (fixed in setUp): v0.6 zero penalty,
    // deduct-then-validate, one-per-sender-per-bundle, ArgOnly
    // recording with callbackCost = 0 so arg == charge == spent.
    function _op(uint256 seed, address sender) internal view returns (UserOpV2 memory) {
        uint256 prefund = bound(seed, 0.01 ether, 2 ether);
        uint256 actual = bound(seed >> 64, 0, 3 ether);
        bool expired = (seed >> 128) % 8 == 0;
        bool badSig = (seed >> 136) % 8 == 0;
        return UserOpV2({
            sender: sender,
            prefund: prefund,
            actualCost: actual,
            execLimit: prefund,
            pmValidLimit: 0,
            meteredGas: actual,
            price: 1,
            callbackCost: 0,
            callbackGas: 0,
            execSucceeds: seed % 3 != 0,
            sigOk: !badSig,
            validAfter: 0,
            validUntil: expired ? uint48(block.timestamp - 1) : uint48(block.timestamp + 1000)
        });
    }

    function _predictOk(UserOpV2 memory op, uint256 depositLeft) internal view returns (bool) {
        if (!op.sigOk) return false;
        if (block.timestamp > op.validUntil) return false;
        if (gSpent[op.sender] + op.prefund > pm.capPerSender()) return false;
        if (depositLeft < op.prefund) return false;
        if (op.actualCost > op.prefund) return false; // AA51
        return true;
    }

    function fund(uint256 amount) external {
        amount = bound(amount, 0.01 ether, 5 ether);
        pm.fundDeposit{value: amount}();
        gDeposit += amount;
        gFunded += amount;
    }

    function withdrawDeposit(uint256 amount) external {
        amount = bound(amount, 0, gDeposit + 1 ether);
        bool shouldOk = amount <= gDeposit;
        try pm.withdrawDeposit(address(this), amount) {
            if (!shouldOk) badSuccess++;
            gDeposit -= amount;
            gWithdrawn += amount;
        } catch {
            if (shouldOk) badFailure++;
        }
    }

    function addStake(uint256 amount) external {
        amount = bound(amount, 0.01 ether, 2 ether);
        pm.addStake{value: amount}(1 days);
        gStake += amount;
        gFunded += amount;
    }

    function unlockAndWithdrawStake(uint256 warpBy) external {
        if (gStake == 0) return;
        pm.unlockStake();
        warpBy = bound(warpBy, 0, 2 days);
        vm.warp(block.timestamp + warpBy);
        bool shouldOk = warpBy >= 1 days;
        try pm.withdrawStake(address(this)) {
            if (!shouldOk) badSuccess++;
            gWithdrawn += gStake;
            gStake = 0;
        } catch {
            if (shouldOk) badFailure++;
        }
    }

    function singleOp(uint256 seed) external {
        address sender = senders[seed % senders.length];
        UserOpV2 memory op = _op(seed, sender);
        UserOpV2[] memory ops = new UserOpV2[](1);
        ops[0] = op;
        bool shouldOk = _predictOk(op, gDeposit);
        try ep.handleOps(address(pm), ops) {
            if (!shouldOk) badSuccess++;
            gDeposit -= op.actualCost;
            gCharged += op.actualCost;
            gSpent[sender] += op.actualCost;
        } catch {
            if (shouldOk) badFailure++;
        }
    }

    function bundleOps(uint256 seed) external {
        uint256 n = 2 + (seed % 2);
        bool sameSender = seed % 4 < 2;
        UserOpV2[] memory ops = new UserOpV2[](n);
        uint256 depositLeft = gDeposit;
        bool shouldOk = !sameSender; // one-per-sender rule
        for (uint256 i = 0; i < n; i++) {
            address sender = sameSender ? senders[seed % 3] : senders[(seed + i) % 3];
            ops[i] = _op(seed >> (i * 32 + 8), sender);
            if (!_predictOk(ops[i], depositLeft)) shouldOk = false;
            depositLeft = depositLeft >= ops[i].prefund ? depositLeft - ops[i].prefund : 0;
        }
        try ep.handleOps(address(pm), ops) {
            if (!shouldOk) badSuccess++;
            for (uint256 i = 0; i < n; i++) {
                gDeposit -= ops[i].actualCost;
                gCharged += ops[i].actualCost;
                gSpent[ops[i].sender] += ops[i].actualCost;
            }
        } catch {
            if (shouldOk) badFailure++;
        }
    }

    function setBehavior(uint256 b) external {
        // Ok or RevertOnce only: both settle and record in v0.6.
        pm.setBehavior(
            b % 2 == 0 ? MockPaymasterV2.PostOpBehavior.Ok : MockPaymasterV2.PostOpBehavior.RevertOnce
        );
    }

    function warp(uint256 dt) external {
        vm.warp(block.timestamp + bound(dt, 1, 1 hours));
    }

    receive() external payable {}
}

contract PaymasterInvariantV2Test is StdInvariant, Test {
    MockEntryPointV2 ep;
    MockPaymasterV2 pm;
    PaymasterHandlerV2 handler;
    address alice = makeAddr("alice");
    address bob = makeAddr("bob");

    function setUp() public {
        vm.warp(1_700_000_000);
        ep = new MockEntryPointV2();
        ep.setVersion(EpVersionV2.V06);
        ep.setOrder(DeductOrderV2.DeductThenValidate);
        ep.setOnePerSender(true);
        pm = new MockPaymasterV2(ep, 10 ether);
        handler = new PaymasterHandlerV2(ep, pm);
        pm.setOperator(address(handler));
        targetContract(address(handler));
    }

    function _deploy(EpVersionV2 v, DeductOrderV2 o, uint256 cap)
        internal
        returns (MockEntryPointV2 ep2, MockPaymasterV2 pm2)
    {
        ep2 = new MockEntryPointV2();
        ep2.setVersion(v);
        ep2.setOrder(o);
        pm2 = new MockPaymasterV2(ep2, cap);
        vm.deal(address(this), 100000 ether);
    }

    function _op(address sender, uint256 prefund, uint256 actual) internal view returns (UserOpV2 memory) {
        return UserOpV2({
            sender: sender,
            prefund: prefund,
            actualCost: actual,
            execLimit: actual, // c+d == g: zero v0.7 penalty by default
            pmValidLimit: 0,
            meteredGas: actual,
            price: 1,
            callbackCost: 0,
            callbackGas: 0,
            execSucceeds: true,
            sigOk: true,
            validAfter: 0,
            validUntil: uint48(block.timestamp + 1000)
        });
    }

    function _single(MockEntryPointV2 ep2, MockPaymasterV2 pm2, UserOpV2 memory op)
        internal
        returns (bool[] memory)
    {
        UserOpV2[] memory ops = new UserOpV2[](1);
        ops[0] = op;
        return ep2.handleOps(address(pm2), ops);
    }

    // ---- invariants: one-per-bundle + honest spent => cap holds ----

    function invariant_conservationV2() public view {
        (uint256 deposit, uint256 stake,,) = ep.info(address(pm));
        assertEq(deposit, handler.gDeposit());
        assertEq(stake, handler.gStake());
        assertEq(address(ep).balance, deposit + stake + ep.bundlerEarned());
        assertEq(handler.gFunded(), deposit + stake + handler.gWithdrawn() + handler.gCharged());
        assertEq(ep.bundlerEarned(), handler.gCharged());
        assertEq(ep.bundlerShortfall(), 0);
    }

    function invariant_capAndSpentMirrorV2() public view {
        for (uint256 i = 0; i < 3; i++) {
            address s = handler.senders(i);
            assertEq(pm.spent(s), handler.gSpent(s));
            assertLe(pm.spent(s), pm.capPerSender());
        }
        assertEq(handler.badSuccess(), 0);
        assertEq(handler.badFailure(), 0);
    }

    // ---- (0) deduction order ----

    function testFuzz_deductOrderOnlyVisibleInsideValidate(uint256 deposit, uint256 prefund) public {
        deposit = bound(deposit, 1, 100 ether);
        prefund = bound(prefund, 1, deposit);
        uint256 actual = prefund / 2;
        // V1 order: validate sees the whole deposit.
        (MockEntryPointV2 epA, MockPaymasterV2 pmA) = _deploy(
            EpVersionV2.V06, DeductOrderV2.ValidateThenDeduct, 1000 ether
        );
        pmA.fundDeposit{value: deposit}();
        _single(epA, pmA, _op(alice, prefund, actual));
        assertEq(pmA.depositSeenInValidate(), deposit);
        // Production order: prefund already gone when validate runs.
        (MockEntryPointV2 epB, MockPaymasterV2 pmB) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 1000 ether
        );
        pmB.fundDeposit{value: deposit}();
        _single(epB, pmB, _op(alice, prefund, actual));
        assertEq(pmB.depositSeenInValidate(), deposit - prefund);
        // Final balances identical under both orders.
        (uint256 depA,,,) = epA.info(address(pmA));
        (uint256 depB,,,) = epB.info(address(pmB));
        assertEq(depA, deposit - actual);
        assertEq(depB, depA);
        assertEq(pmA.spent(alice), pmB.spent(alice));
    }

    function test_deductOrderFailureRollsBackEverything() public {
        for (uint256 k = 0; k < 2; k++) {
            DeductOrderV2 o = k == 0 ? DeductOrderV2.ValidateThenDeduct : DeductOrderV2.DeductThenValidate;
            (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(EpVersionV2.V06, o, 100 ether);
            pm2.setReserve(true);
            pm2.fundDeposit{value: 10 ether}();
            UserOpV2[] memory ops = new UserOpV2[](2);
            ops[0] = _op(alice, 3 ether, 3 ether);
            ops[1] = _op(bob, 2 ether, 2 ether);
            ops[1].sigOk = false; // second validate fails
            vm.expectRevert(bytes("AA34 signature/time/cap"));
            ep2.handleOps(address(pm2), ops);
            (uint256 deposit,,,) = ep2.info(address(pm2));
            assertEq(deposit, 10 ether); // pre-deductions undone
            assertEq(pm2.spent(alice), 0);
            assertEq(pm2.reserved(alice), 0); // reserve rolled back
            assertEq(ep2.bundlerEarned(), 0);
            assertEq(ep2.validateAttempts(), 0); // counter rolled back too
        }
    }

    // ---- (A) cap quantifier ----

    function test_capCounterexample12Not20() public {
        // Minimal counterexample, exact units: R=10,
        // m1=m2=10, each charges 6, total 12 -- not N*R=20.
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 10
        );
        pm2.fundDeposit{value: 100}();
        UserOpV2[] memory ops = new UserOpV2[](2);
        ops[0] = _op(alice, 10, 6);
        ops[1] = _op(alice, 10, 6);
        ep2.handleOps(address(pm2), ops);
        assertEq(pm2.spent(alice), 12);
        assertEq(pm2.spent(alice) - 10, 2); // excess
        assertLt(pm2.spent(alice) - 10, (2 - 1) * 10); // < (N-1)R
    }

    function testFuzz_capExcessBoundAndTightCorner(uint256 seed, uint8 nRaw, uint256 rRaw) public {
        uint256 n = bound(nRaw, 2, 8);
        uint256 r = bound(rRaw, 10, 10000);
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, r
        );
        pm2.fundDeposit{value: n * r}();
        UserOpV2[] memory ops = new UserOpV2[](n);
        uint256 total = 0;
        for (uint256 i = 0; i < n; i++) {
            uint256 m = 1 + ((seed >> (i * 16)) % r); // m_i <= R
            uint256 c = (m * ((seed >> (i * 8 + 3)) % 101)) / 100; // c_i <= m_i
            ops[i] = _op(alice, m, c);
            total += c;
        }
        ep2.handleOps(address(pm2), ops);
        assertEq(pm2.spent(alice), total);
        assertLe(total, n * r);
        if (total > r) assertLe(total - r, (n - 1) * r);
        // Tight corner (the only case V1 measured): c_i=m_i=R.
        (MockEntryPointV2 ep3, MockPaymasterV2 pm3) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, r
        );
        pm3.fundDeposit{value: n * r}();
        for (uint256 i = 0; i < n; i++) ops[i] = _op(alice, r, r);
        ep3.handleOps(address(pm3), ops);
        assertEq(pm3.spent(alice), n * r);
        assertEq(pm3.spent(alice) - r, (n - 1) * r);
    }

    function testFuzz_onePerBundleSequentialCapHolds(uint256 seed) public {
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 10 ether
        );
        ep2.setOnePerSender(true);
        pm2.fundDeposit{value: 100 ether}();
        for (uint256 i = 0; i < 8; i++) {
            uint256 prefund = bound(seed >> (i * 24), 0.01 ether, 4 ether);
            uint256 actual = bound(seed >> (i * 24 + 12), 0, 4 ether);
            uint256 spentBefore = pm2.spent(alice);
            bool shouldOk = spentBefore + prefund <= 10 ether && actual <= prefund;
            try this._singleExternal(ep2, pm2, _op(alice, prefund, actual)) {
                assertTrue(shouldOk);
                assertEq(pm2.spent(alice), spentBefore + actual);
            } catch {
                assertFalse(shouldOk);
                assertEq(pm2.spent(alice), spentBefore); // rejection free
            }
            assertLe(pm2.spent(alice), 10 ether);
        }
    }

    function _singleExternal(MockEntryPointV2 ep2, MockPaymasterV2 pm2, UserOpV2 memory op) external {
        _single(ep2, pm2, op);
    }

    function test_onePerBundleRuleIsBundleLevelNotValidate() public {
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 10
        );
        pm2.fundDeposit{value: 100}();
        UserOpV2[] memory ops = new UserOpV2[](2);
        ops[0] = _op(alice, 10, 6);
        ops[1] = _op(alice, 10, 6);
        // Without the rule the PM validate alone lets both through.
        ep2.handleOps(address(pm2), ops);
        assertEq(pm2.spent(alice), 12);
        // With the rule the same bundle is rejected whole, free.
        (MockEntryPointV2 ep3, MockPaymasterV2 pm3) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 10
        );
        ep3.setOnePerSender(true);
        pm3.fundDeposit{value: 100}();
        vm.expectRevert(bytes("one per sender"));
        ep3.handleOps(address(pm3), ops);
        assertEq(pm3.spent(alice), 0);
        (uint256 deposit,,,) = ep3.info(address(pm3));
        assertEq(deposit, 100);
    }

    function test_onePerBundleInsufficientWhenSpentUnderRecords() public {
        // Sufficiency needs spent to not underestimate history.
        // No-record postOp breaks it across bundles: 6+6 > cap 10.
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 10
        );
        ep2.setOnePerSender(true);
        pm2.setRecordMode(MockPaymasterV2.RecordMode.None, 0);
        pm2.fundDeposit{value: 100}();
        _single(ep2, pm2, _op(alice, 10, 6));
        _single(ep2, pm2, _op(alice, 10, 6));
        assertEq(pm2.spent(alice), 0);
        assertEq(ep2.bundlerEarned(), 12); // real spend over cap
        (uint256 deposit,,,) = ep2.info(address(pm2));
        assertEq(deposit, 88);
    }

    // ---- (B) postOp leak ----

    function testFuzz_postOpLeakBoundCi(uint256 prefund, uint256 actual, uint8 mode) public {
        prefund = bound(prefund, 1, 10 ether);
        actual = bound(actual, 0, prefund);
        uint256 m = mode % 5;
        EpVersionV2 v = (m == 1 || m == 2 || m == 3) ? EpVersionV2.V07 : EpVersionV2.V06;
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(v, DeductOrderV2.DeductThenValidate, 100 ether);
        pm2.fundDeposit{value: 20 ether}();
        if (m == 0 || m == 1) pm2.setRecordMode(MockPaymasterV2.RecordMode.None, 0);
        if (m == 2) pm2.setEmptyContext(true);
        if (m == 3) pm2.setBehavior(MockPaymasterV2.PostOpBehavior.RevertAlways);
        if (m == 4) {
            pm2.setBehavior(MockPaymasterV2.PostOpBehavior.RevertOnce);
            pm2.setRecordMode(MockPaymasterV2.RecordMode.None, 0);
        }
        bool[] memory out = _single(ep2, pm2, _op(alice, prefund, actual));
        // Charge always lands; spent never does. Leak == c_i.
        assertEq(ep2.bundlerEarned(), actual);
        (uint256 deposit,,,) = ep2.info(address(pm2));
        assertEq(deposit, 20 ether - actual);
        assertEq(pm2.spent(alice), 0);
        assertLe(actual, prefund);
        if (m == 2) {
            assertEq(ep2.postOpSkipped(), 1);
            assertEq(ep2.postOpAttempts(), 0);
            assertTrue(out[0]);
        } else if (m == 3) {
            assertEq(ep2.postOpAttempts(), 1); // no v0.7 recall
            assertFalse(out[0]);
        } else if (m == 4) {
            assertEq(ep2.postOpAttempts(), 2); // v0.6 recall
            assertFalse(out[0]);
        }
    }

    function test_postOpVersionSemantics() public {
        // v0.6 revert-once: recall records, charge applies.
        (MockEntryPointV2 epA, MockPaymasterV2 pmA) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 100 ether
        );
        pmA.fundDeposit{value: 10 ether}();
        pmA.setBehavior(MockPaymasterV2.PostOpBehavior.RevertOnce);
        bool[] memory outA = _single(epA, pmA, _op(alice, 1 ether, 1 ether));
        assertFalse(outA[0]);
        assertEq(epA.postOpAttempts(), 2);
        assertEq(pmA.spent(alice), 1 ether);
        // v0.6 revert-always: AA50-style, whole bundle dies free.
        pmA.setBehavior(MockPaymasterV2.PostOpBehavior.RevertAlways);
        vm.expectRevert(bytes("postOp always"));
        _single(epA, pmA, _op(alice, 1 ether, 1 ether));
        assertEq(pmA.spent(alice), 1 ether);
        (uint256 depA,,,) = epA.info(address(pmA));
        assertEq(depA, 9 ether);
        // v0.7 revert-always: internal settle, charge lands,
        // no recall, spent leaks the full c_i.
        (MockEntryPointV2 epB, MockPaymasterV2 pmB) = _deploy(
            EpVersionV2.V07, DeductOrderV2.DeductThenValidate, 100 ether
        );
        pmB.fundDeposit{value: 10 ether}();
        pmB.setBehavior(MockPaymasterV2.PostOpBehavior.RevertAlways);
        bool[] memory outB = _single(epB, pmB, _op(alice, 1 ether, 1 ether));
        assertFalse(outB[0]);
        assertEq(epB.postOpAttempts(), 1);
        assertEq(epB.bundlerEarned(), 1 ether);
        assertEq(pmB.spent(alice), 0);
        // v0.7 empty context: callback skipped, charge lands.
        (MockEntryPointV2 epC, MockPaymasterV2 pmC) = _deploy(
            EpVersionV2.V07, DeductOrderV2.DeductThenValidate, 100 ether
        );
        pmC.fundDeposit{value: 10 ether}();
        pmC.setEmptyContext(true);
        bool[] memory outC = _single(epC, pmC, _op(alice, 1 ether, 0.7 ether));
        assertTrue(outC[0]);
        assertEq(epC.postOpAttempts(), 0);
        assertEq(epC.postOpSkipped(), 1);
        assertEq(epC.bundlerEarned(), 0.7 ether);
        assertEq(pmC.spent(alice), 0);
    }

    function test_postOpBurnGasCannotLowerCharge() public {
        uint256[2] memory earned;
        for (uint256 k = 0; k < 2; k++) {
            (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
                EpVersionV2.V07, DeductOrderV2.DeductThenValidate, 100 ether
            );
            pm2.fundDeposit{value: 10 ether}();
            if (k == 1) pm2.setBehavior(MockPaymasterV2.PostOpBehavior.WasteGas);
            _single(ep2, pm2, _op(alice, 1 ether, 0.8 ether));
            earned[k] = ep2.bundlerEarned();
            (uint256 deposit,,,) = ep2.info(address(pm2));
            assertEq(deposit, 10 ether - earned[k]); // no extraction
        }
        assertEq(earned[0], earned[1]);
    }

    function test_reserveStuckWhenContextEmptyV07() public {
        // Reserve + empty context: reserve never released, cap
        // permanently consumed (over-record: safe, not live).
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V07, DeductOrderV2.DeductThenValidate, 10
        );
        pm2.setReserve(true);
        pm2.setEmptyContext(true);
        pm2.fundDeposit{value: 100}();
        _single(ep2, pm2, _op(alice, 10, 6));
        assertEq(pm2.spent(alice), 0);
        assertEq(pm2.reserved(alice), 10);
        vm.expectRevert(bytes("AA34 signature/time/cap"));
        _single(ep2, pm2, _op(alice, 1, 1));
    }

    // ---- (C) fee formulas ----

    function testFuzz_feePrefundAndPenalty(uint256 seed) public view {
        uint256 a = bound(seed, 0, 1e7);
        uint256 b = bound(seed >> 32, 0, 1e7);
        uint256 c = bound(seed >> 64, 0, 1e7);
        uint256 d = bound(seed >> 96, 0, 1e7);
        uint256 e = bound(seed >> 128, 0, 1e7);
        uint256 pMax = bound(seed >> 160, 0, 1e9);
        uint256 prefund = ep.prefundOf(a, b, c, d, e, pMax);
        assertEq(prefund, (a + b + c + d + e) * pMax);
        assertEq(ep.penaltyGasV06(), 0);
        // Raising only a/b/e: prefund up full delta*pMax.
        assertEq(ep.prefundOf(a + 12345, b, c, d, e, pMax), prefund + 12345 * pMax);
        assertEq(ep.prefundOf(a, b + 12345, c, d, e, pMax), prefund + 12345 * pMax);
        assertEq(ep.prefundOf(a, b, c, d, e + 12345, pMax), prefund + 12345 * pMax);
    }

    function testFuzz_feeChargeAndArg(uint256 seed) public view {
        uint256 c = bound(seed, 0, 1e7);
        uint256 d = bound(seed >> 32, 0, 1e7);
        uint256 g = bound(seed >> 64, 0, 2e7);
        uint256 p = bound(seed >> 96, 0, 1e9);
        uint256 prefund = bound(seed >> 128, 0, 1e16);
        uint256 cbGas = g == 0 ? 0 : seed % (g + 1);
        uint256 pen = ep.penaltyGasV07(c, d, g);
        assertEq(pen, c + d > g ? (c + d - g) / 10 : 0);
        uint256 raw = ep.rawChargeV07(c, d, g, p);
        assertEq(raw, (g + pen) * p);
        (uint256 charge, uint256 shortfall) = ep.chargeV07(c, d, g, p, prefund);
        assertEq(charge, raw < prefund ? raw : prefund);
        assertEq(shortfall, raw - charge);
        // postOp arg excludes callback + penalty.
        uint256 arg = ep.postOpArgV07(g, cbGas, p);
        assertEq(arg, (g - cbGas) * p);
        if (shortfall == 0) assertEq(charge - arg, cbGas * p + pen * p);
    }

    function test_v07MergedPenaltyNo40000Threshold() public view {
        // c=100, d=50, g=90, p=2: unused 60, penalty 6 gas.
        assertEq(ep.penaltyGasV07(100, 50, 90), 6);
        assertEq(ep.rawChargeV07(100, 50, 90, 2), 192);
        // No 40000 threshold: unused 15 already penalties 1.
        assertEq(ep.penaltyGasV07(15, 0, 0), 1);
        assertEq(ep.penaltyGasV07(9, 0, 0), 0); // integer floor only
        assertEq(ep.penaltyGasV07(10, 0, 0), 1);
        // Merged: splitting the same unused across c/d is equal.
        assertEq(ep.penaltyGasV07(100, 50, 90), ep.penaltyGasV07(150, 0, 90));
        assertEq(ep.penaltyGasV07(100, 50, 90), ep.penaltyGasV07(0, 150, 90));
        // prefund example: (10+20+100+50+30)*3 = 630.
        assertEq(ep.prefundOf(10, 20, 100, 50, 30, 3), 630);
    }

    function test_v06ZeroPenaltySavingVsFixture() public {
        // Same pre-penalty cost: fixture taxes (max-actual)/10,
        // v0.6 does not. Saving is a smaller charge, not a credit.
        (MockEntryPointV2 epA, MockPaymasterV2 pmA) = _deploy(
            EpVersionV2.FixtureV1, DeductOrderV2.ValidateThenDeduct, 100 ether
        );
        pmA.fundDeposit{value: 10 ether}();
        _single(epA, pmA, _op(alice, 1 ether, 0.1 ether));
        assertEq(epA.bundlerEarned(), 0.1 ether + 0.09 ether);
        (MockEntryPointV2 epB, MockPaymasterV2 pmB) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 100 ether
        );
        pmB.fundDeposit{value: 10 ether}();
        _single(epB, pmB, _op(alice, 1 ether, 0.1 ether));
        assertEq(epB.bundlerEarned(), 0.1 ether);
        assertEq(epA.bundlerEarned() - epB.bundlerEarned(), (1 ether - 0.1 ether) / 10);
        (uint256 depB,,,) = epB.info(address(pmB));
        assertEq(depB, 10 ether - 0.1 ether); // nothing extra extracted
    }

    function test_recordArgOnlyLeaksCallbackPlusPenalty() public {
        // v0.7: c=100,d=50,g=90,p=2, callback 10 gas.
        // charge=(90+6)*2=192, arg=(90-10)*2=160, leak=32
        // = callback 20 + penalty 12.
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V07, DeductOrderV2.DeductThenValidate, 100000
        );
        pm2.fundDeposit{value: 100000}();
        UserOpV2 memory op = _op(alice, 630, 180);
        op.execLimit = 100;
        op.pmValidLimit = 50;
        op.meteredGas = 90;
        op.price = 2;
        op.callbackCost = 20;
        op.callbackGas = 10;
        _single(ep2, pm2, op);
        assertEq(ep2.bundlerEarned(), 192);
        assertEq(pm2.spent(alice), 160);
        assertEq(ep2.bundlerEarned() - pm2.spent(alice), 32);
        // Allowance exactly covering callback+penalty closes it;
        // a short allowance leaks only the uncovered part.
        (MockEntryPointV2 ep3, MockPaymasterV2 pm3) = _deploy(
            EpVersionV2.V07, DeductOrderV2.DeductThenValidate, 100000
        );
        pm3.fundDeposit{value: 100000}();
        pm3.setRecordMode(MockPaymasterV2.RecordMode.ArgPlusAllowance, 32);
        _single(ep3, pm3, op);
        assertEq(pm3.spent(alice), 192);
        (MockEntryPointV2 ep4, MockPaymasterV2 pm4) = _deploy(
            EpVersionV2.V07, DeductOrderV2.DeductThenValidate, 100000
        );
        pm4.fundDeposit{value: 100000}();
        pm4.setRecordMode(MockPaymasterV2.RecordMode.ArgPlusAllowance, 20);
        _single(ep4, pm4, op);
        assertEq(ep4.bundlerEarned() - pm4.spent(alice), 12);
    }

    function test_overPrefundV06AA51V07MinCap() public {
        // v0.6: actual > prefund kills the whole bundle, prior
        // op included, nobody charged.
        (MockEntryPointV2 epA, MockPaymasterV2 pmA) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 100 ether
        );
        pmA.fundDeposit{value: 10 ether}();
        UserOpV2[] memory ops = new UserOpV2[](2);
        ops[0] = _op(alice, 1 ether, 1 ether);
        ops[1] = _op(bob, 1 ether, 3 ether);
        vm.expectRevert(bytes("AA51 prefund short"));
        epA.handleOps(address(pmA), ops);
        (uint256 depA,,,) = epA.info(address(pmA));
        assertEq(depA, 10 ether);
        assertEq(pmA.spent(alice), 0);
        assertEq(epA.bundlerEarned(), 0);
        // v0.7: charge = min(actual, prefund), op fails, whole
        // prefund taken, shortfall on the bundler.
        (MockEntryPointV2 epB, MockPaymasterV2 pmB) = _deploy(
            EpVersionV2.V07, DeductOrderV2.DeductThenValidate, 100 ether
        );
        pmB.fundDeposit{value: 10 ether}();
        UserOpV2 memory op = _op(alice, 100, 0);
        op.execLimit = 100;
        op.pmValidLimit = 0;
        op.meteredGas = 300;
        op.price = 1; // raw 300 > prefund 100
        bool[] memory out = _single(epB, pmB, op);
        assertFalse(out[0]);
        assertEq(epB.bundlerEarned(), 100);
        assertEq(epB.bundlerShortfall(), 200);
        (uint256 depB,,,) = epB.info(address(pmB));
        assertEq(depB, 10 ether - 100); // never billed past prefund
    }

    // ---- (D) deposit drain ----

    function testFuzz_depositDrainThreshold(uint256 deposit, uint256 prefund, uint256 withdraw) public {
        deposit = bound(deposit, 1, 50 ether);
        prefund = bound(prefund, 1, deposit);
        withdraw = bound(withdraw, 0, deposit);
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 1000 ether
        );
        pm2.fundDeposit{value: deposit}();
        pm2.withdrawDeposit(address(this), withdraw); // instant, full
        if (deposit - withdraw >= prefund) {
            _single(ep2, pm2, _op(alice, prefund, prefund));
            assertEq(pm2.spent(alice), prefund);
        } else {
            vm.expectRevert(bytes("AA31 deposit too low"));
            _single(ep2, pm2, _op(alice, prefund, prefund));
            assertEq(pm2.spent(alice), 0);
            assertEq(ep2.bundlerEarned(), 0);
        }
    }

    function test_depositDrainKillsInFlightOpAndRefillRevives() public {
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 100 ether
        );
        pm2.fundDeposit{value: 5 ether}();
        pm2.addStake{value: 2 ether}(1 days);
        uint256 balBefore = address(this).balance;
        pm2.withdrawDeposit(address(this), 5 ether); // instant drain
        assertEq(address(this).balance, balBefore + 5 ether); // full, no slash
        (, uint256 stake,,) = ep2.info(address(pm2));
        assertEq(stake, 2 ether); // stake untouched, covers nothing
        vm.expectRevert(bytes("AA31 deposit too low"));
        _single(ep2, pm2, _op(alice, 1 ether, 1 ether));
        assertEq(ep2.bundlerEarned(), 0);
        // Refill to prefund-1 still dead; exactly prefund revives.
        pm2.fundDeposit{value: 1 ether - 1}();
        vm.expectRevert(bytes("AA31 deposit too low"));
        _single(ep2, pm2, _op(alice, 1 ether, 1 ether));
        pm2.fundDeposit{value: 1}();
        _single(ep2, pm2, _op(alice, 1 ether, 1 ether));
        assertEq(pm2.spent(alice), 1 ether);
        // Stake still delayed, boundary inclusive.
        pm2.unlockStake();
        vm.warp(block.timestamp + 1 days - 1);
        vm.expectRevert(bytes("still locked"));
        pm2.withdrawStake(address(this));
        vm.warp(block.timestamp + 1);
        pm2.withdrawStake(address(this));
    }

    function test_validationRejectionZeroDepositChargeOnly() public {
        // Zero deposit charge is all this fixture can claim;
        // bundler simulation / reverted-bundle gas and ERC-7562
        // reputation throttling are out of model (see header D).
        (MockEntryPointV2 ep2, MockPaymasterV2 pm2) = _deploy(
            EpVersionV2.V06, DeductOrderV2.DeductThenValidate, 100 ether
        );
        pm2.fundDeposit{value: 5 ether}();
        UserOpV2 memory op = _op(alice, 1 ether, 1 ether);
        op.sigOk = false;
        vm.expectRevert(bytes("AA34 signature/time/cap"));
        _single(ep2, pm2, op);
        (uint256 deposit,,,) = ep2.info(address(pm2));
        assertEq(deposit, 5 ether);
        assertEq(ep2.bundlerEarned(), 0);
        assertEq(pm2.spent(alice), 0);
    }

    receive() external payable {}
}
