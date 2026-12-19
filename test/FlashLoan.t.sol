// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// V2 (revised after adversarial review): finding A-D regressions appended; V1 model
// kept, with three switches added: taxBps on the token (fee-on-
// transfer), checkReceived on the pool (received-amount coverage),
// DirectRepay receiver mode (direct transfer inside the callback).
// Pool-balance invariant is now a LOWER bound plus exact ghost
// reconciliation including direct transfers (finding A).
// ERC-3156-style flash loan, one file: MockERC20V2 + FlashPoolV2 +
// configurable MockReceiverV2. Pool semantics, in order:
//   1. token must be the pool token; amount <= pool balance
//      (= maxFlashLoan). No separate liquidity accounting: the
//      balance IS the lendable amount, so a nested loan inside the
//      callback sees balance - outer amount.
//   2. fee = floor(amount * feeBps / 10_000) (ceil variant switch).
//      Floor rounding makes dust loans free: fee == 0 iff
//      amount * feeBps < 10_000. Pinned exactly, both variants.
//   3. transfer amount to receiver, call onFlashLoan(initiator,
//      token, amount, fee, data), require the ERC-3156 magic
//      keccak256("ERC3156FlashBorrower.onFlashLoan") back.
//   4. pull amount + fee via transferFrom(receiver): repayment is
//      allowance-based, so the receiver must approve inside the
//      callback. Any shortfall / wrong magic / steal attempt
//      reverts the WHOLE transaction: the loan transfer, the
//      callback's side effects and its approvals all roll back.
// There is deliberately NO reentrancy guard: nested same-pool flash
// loans inside the callback are legal and each pays its own fee;
// the invariant ghost sums outer + inner fees.
// @dev Quantifier notes, stated before the tests so nobody over-reads:
//      - "Pool only gains the fee" is per successful loan, measured
//        pool-balance-before vs after. During the callback the pool
//        is DOWN the full amount; anything reading pool balance
//        mid-callback (price, share rate) sees the drained state.
//      - Atomicity protects the pool, not third parties the
//        receiver interacts with mid-callback: those calls see the
//        borrowed funds as the receiver's own balance.
//      - The initiator need not be the receiver. A receiver that
//        approves unconditionally can be griefed: anyone initiates,
//        receiver pays the fee from its own funds, repeat until its
//        fee reserve is gone. onlySelfInitiated receiver flag is
//        the guard; both behaviours pinned.
//      - fee == 0 dust loans still run the callback: free capital
//        for one transaction, bounded by the dust threshold, not
//        by maxFlashLoan. Ceil rounding removes the free band but
//        charges 1 wei on a 1 wei loan at any feeBps > 0.

contract MockERC20V2 {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;
    // fee-on-transfer tax in bps, burned on every transfer/transferFrom:
    // sender loses the full amount, recipient gains amount - tax.
    uint256 public immutable taxBps;

    constructor(uint256 taxBps_) {
        taxBps = taxBps_;
    }

    function _tax(uint256 amount) internal view returns (uint256) {
        return (amount * taxBps) / 10_000;
    }

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        require(balanceOf[msg.sender] >= amount, "bal");
        uint256 tax = _tax(amount);
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount - tax;
        totalSupply -= tax;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        require(allowance[from][msg.sender] >= amount, "allow");
        require(balanceOf[from] >= amount, "bal");
        uint256 tax = _tax(amount);
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount - tax;
        totalSupply -= tax;
        return true;
    }
}

interface IFlashBorrowerV2 {
    function onFlashLoan(address initiator, address token, uint256 amount, uint256 fee, bytes calldata data)
        external
        returns (bytes32);
}

contract FlashPoolV2 {
    bytes32 public constant CALLBACK_SUCCESS = keccak256("ERC3156FlashBorrower.onFlashLoan");

    MockERC20V2 public immutable token;
    uint256 public immutable feeBps;
    bool public immutable ceilFee;
    // finding B hardening: require the pull to actually DELIVER
    // amount + fee to the pool balance (fee-on-transfer tokens
    // deliver less; without this the shortfall eats principal).
    bool public immutable checkReceived;

    constructor(MockERC20V2 token_, uint256 feeBps_, bool ceilFee_, bool checkReceived_) {
        token = token_;
        feeBps = feeBps_;
        ceilFee = ceilFee_;
        checkReceived = checkReceived_;
    }

    function maxFlashLoan(address token_) external view returns (uint256) {
        if (token_ != address(token)) return 0;
        return token.balanceOf(address(this));
    }

    function flashFee(address token_, uint256 amount) public view returns (uint256) {
        require(token_ == address(token), "token");
        uint256 raw = amount * feeBps;
        if (ceilFee) return (raw + 9_999) / 10_000;
        return raw / 10_000;
    }

    function flashLoan(IFlashBorrowerV2 receiver, address token_, uint256 amount, bytes calldata data)
        external
        returns (bool)
    {
        require(token_ == address(token), "token");
        require(amount <= token.balanceOf(address(this)), "liquidity");
        uint256 fee = flashFee(token_, amount);
        require(token.transfer(address(receiver), amount), "send");
        bytes32 magic = receiver.onFlashLoan(msg.sender, token_, amount, fee, data);
        require(magic == CALLBACK_SUCCESS, "magic");
        uint256 balBeforePull = token.balanceOf(address(this));
        require(token.transferFrom(address(receiver), address(this), amount + fee), "repay");
        if (checkReceived) {
            require(token.balanceOf(address(this)) - balBeforePull >= amount + fee, "received");
        }
        return true;
    }
}

contract MockReceiverV2 is IFlashBorrowerV2 {
    enum Mode {
        Honest, // approve amount + fee, return magic
        WrongMagic, // approve fully, return wrong magic
        NoApprove, // return magic, approve nothing
        ApproveShort, // approve amount + fee - 1
        Steal, // forward amount to accomplice, approve nothing
        Nested, // take a second same-pool loan inside the callback
        DirectRepay // finding A: direct-transfer amount+fee to pool, still approve
    }

    MockERC20V2 public immutable token;
    FlashPoolV2 public pool;
    Mode public mode;
    address public accomplice;
    uint256 public nestedAmount;
    bool public onlySelfInitiated;
    bool internal nestedDone;

    // callback observations
    uint256 public callbackCount;
    address public lastInitiator;
    uint256 public lastFee;
    uint256 public poolBalanceDuring;
    uint256 public ownBalanceDuring;
    bytes32 public lastDataHash;

    constructor(MockERC20V2 token_) {
        token = token_;
    }

    function setPool(FlashPoolV2 pool_) external {
        pool = pool_;
    }

    function configure(Mode mode_, address accomplice_, uint256 nestedAmount_, bool onlySelfInitiated_) external {
        mode = mode_;
        accomplice = accomplice_;
        nestedAmount = nestedAmount_;
        onlySelfInitiated = onlySelfInitiated_;
        nestedDone = false;
    }

    function initiate(uint256 amount) external returns (bool) {
        return pool.flashLoan(this, address(token), amount, "");
    }

    function onFlashLoan(address initiator, address, uint256 amount, uint256 fee, bytes calldata data)
        external
        returns (bytes32)
    {
        require(msg.sender == address(pool), "pool only");
        if (onlySelfInitiated) require(initiator == address(this), "initiator");
        callbackCount++;
        lastInitiator = initiator;
        lastFee = fee;
        lastDataHash = keccak256(data);
        poolBalanceDuring = token.balanceOf(address(pool));
        ownBalanceDuring = token.balanceOf(address(this));

        if (mode == Mode.WrongMagic) {
            token.approve(address(pool), amount + fee);
            return bytes32(uint256(0xdead));
        }
        if (mode == Mode.NoApprove) {
            return pool.CALLBACK_SUCCESS();
        }
        if (mode == Mode.ApproveShort) {
            token.approve(address(pool), amount + fee - 1);
            return pool.CALLBACK_SUCCESS();
        }
        if (mode == Mode.Steal) {
            token.transfer(accomplice, amount);
            return pool.CALLBACK_SUCCESS();
        }
        if (mode == Mode.DirectRepay) {
            // direct repayment of principal does NOT cancel the pool's
            // forced pull: pool keeps this transfer AND pulls
            // amount + fee again (finding: final 20_018 vs ghost 10_018).
            token.transfer(address(pool), amount);
        }
        if (mode == Mode.Nested && !nestedDone) {
            nestedDone = true;
            pool.flashLoan(this, address(token), nestedAmount, "");
        }
        token.approve(address(pool), amount + fee);
        return pool.CALLBACK_SUCCESS();
    }
}

contract FlashLoanHandlerV2 is Test {
    MockERC20V2 public token;
    FlashPoolV2 public pool;
    MockReceiverV2[] public receivers;
    address public accomplice;

    uint256 public ghostBase;
    uint256 public ghostDeposits;
    uint256 public ghostFees;
    uint256 public ghostDirect;
    uint256 public ghostMinted;
    uint256 public attempts;
    uint256 public successes;
    uint256 public reverts;

    constructor(MockERC20V2 token_, FlashPoolV2 pool_, MockReceiverV2[] memory receivers_, address accomplice_) {
        token = token_;
        pool = pool_;
        accomplice = accomplice_;
        for (uint256 i = 0; i < receivers_.length; i++) {
            receivers.push(receivers_[i]);
        }
        ghostBase = token.balanceOf(address(pool));
        ghostMinted = token.totalSupply();
    }

    function deposit(uint256 amount) external {
        amount = bound(amount, 0, 1e22);
        token.mint(address(pool), amount);
        ghostDeposits += amount;
        ghostMinted += amount;
    }

    function loan(uint256 receiverSeed, uint256 amount, uint256 modeSeed) external {
        MockReceiverV2 receiver = receivers[receiverSeed % receivers.length];
        uint256 bal = token.balanceOf(address(pool));
        // include over-max amounts so the liquidity revert is exercised
        amount = bound(amount, 0, bal + bal / 10 + 1);
        MockReceiverV2.Mode mode = MockReceiverV2.Mode(modeSeed % 7);
        uint256 nestedAmount = amount / 2;
        if (mode == MockReceiverV2.Mode.DirectRepay) {
            // direct repay + forced pull needs reserve >= amount + 2*fee
            amount = bound(amount, 0, 4_000 ether);
            nestedAmount = 0;
        }
        receiver.configure(mode, accomplice, nestedAmount, false);
        attempts++;
        try pool.flashLoan(receiver, address(token), amount, "handler") {
            successes++;
            uint256 fee = pool.flashFee(address(token), amount);
            if (mode == MockReceiverV2.Mode.Nested) {
                fee += pool.flashFee(address(token), nestedAmount);
            }
            ghostFees += fee;
            if (mode == MockReceiverV2.Mode.DirectRepay) {
                ghostDirect += amount;
            }
        } catch {
            reverts++;
        }
    }
}

contract FlashLoanInvariantV2Test is StdInvariant, Test {
    MockERC20V2 internal token;
    FlashPoolV2 internal pool; // feeBps 25, floor
    MockReceiverV2 internal receiver;
    address internal accomplice = address(0xACC0);
    address internal attacker = address(0xA77AC);
    FlashLoanHandlerV2 internal handler;

    uint256 internal constant SEED = 1_000_000 ether;

    function setUp() public {
        token = new MockERC20V2(0);
        pool = new FlashPoolV2(token, 25, false, false);
        token.mint(address(pool), SEED);

        receiver = new MockReceiverV2(token);
        receiver.setPool(pool);
        token.mint(address(receiver), 10_000 ether); // fee reserve

        MockReceiverV2[] memory receivers = new MockReceiverV2[](3);
        receivers[0] = receiver;
        for (uint256 i = 1; i < 3; i++) {
            receivers[i] = new MockReceiverV2(token);
            receivers[i].setPool(pool);
            token.mint(address(receivers[i]), 10_000 ether);
        }
        handler = new FlashLoanHandlerV2(token, pool, receivers, accomplice);
        targetContract(address(handler));
    }

    // ---------- invariants (any sequence, ghost reconciliation) ----------

    // finding A: equality with fees alone is FALSE once direct
    // transfers inside the callback are allowed; the sound
    // assertion is the lower bound, exactness needs ghostDirect.
    function invariant_poolBalanceLowerBound() public view {
        assertGe(
            token.balanceOf(address(pool)),
            handler.ghostBase() + handler.ghostDeposits() + handler.ghostFees(),
            "pool >= base + deposits + fees"
        );
    }

    function invariant_poolBalanceExactWithDirect() public view {
        assertEq(
            token.balanceOf(address(pool)),
            handler.ghostBase() + handler.ghostDeposits() + handler.ghostFees() + handler.ghostDirect(),
            "pool = base + deposits + fees + direct"
        );
    }

    function invariant_supplyConserved() public view {
        uint256 sum = token.balanceOf(address(pool)) + token.balanceOf(accomplice);
        for (uint256 i = 0; i < 3; i++) {
            sum += token.balanceOf(address(handler.receivers(i)));
        }
        assertEq(sum, handler.ghostMinted(), "supply conserved");
        assertEq(token.totalSupply(), handler.ghostMinted(), "totalSupply ghost");
    }

    function invariant_noAllowanceResidue() public view {
        for (uint256 i = 0; i < 3; i++) {
            assertEq(token.allowance(address(handler.receivers(i)), address(pool)), 0, "allowance residue");
        }
    }

    function invariant_attemptsPartition() public view {
        assertEq(handler.attempts(), handler.successes() + handler.reverts(), "partition");
    }

    // ---------- unit: bounds and fee ----------

    function test_maxFlashLoanAndWrongToken() public {
        assertEq(pool.maxFlashLoan(address(token)), SEED);
        assertEq(pool.maxFlashLoan(address(0xBEEF)), 0);
        vm.expectRevert(bytes("token"));
        pool.flashFee(address(0xBEEF), 100);
        vm.expectRevert(bytes("token"));
        pool.flashLoan(receiver, address(0xBEEF), 100, "");
        vm.expectRevert(bytes("liquidity"));
        pool.flashLoan(receiver, address(token), SEED + 1, "");
    }

    function test_fullLiquidityLoan() public {
        receiver.configure(MockReceiverV2.Mode.Honest, accomplice, 0, false);
        uint256 fee = pool.flashFee(address(token), SEED);
        pool.flashLoan(receiver, address(token), SEED, "");
        assertEq(token.balanceOf(address(pool)), SEED + fee);
        assertEq(receiver.poolBalanceDuring(), 0, "pool fully drained mid-callback");
    }

    function test_feeExactFloorAndDustFreeBand() public {
        FlashPoolV2 p9 = new FlashPoolV2(token, 9, false, false); // 0.09%
        assertEq(p9.flashFee(address(token), 10_000), 9);
        assertEq(p9.flashFee(address(token), 1_111), 0, "1111*9=9999 < 10000 free");
        assertEq(p9.flashFee(address(token), 1_112), 1, "1112*9=10008");
        // free band is exactly amount * feeBps < 10_000
        token.mint(address(p9), 1_000_000);
        MockReceiverV2 r = new MockReceiverV2(token);
        r.setPool(p9);
        r.configure(MockReceiverV2.Mode.Honest, accomplice, 0, false);
        p9.flashLoan(r, address(token), 1_111, "");
        assertEq(token.balanceOf(address(p9)), 1_000_000, "dust loan paid zero fee");
        assertEq(r.callbackCount(), 1, "callback still ran for free");
    }

    function test_ceilFeeRemovesFreeBand() public {
        FlashPoolV2 pc = new FlashPoolV2(token, 9, true, false);
        assertEq(pc.flashFee(address(token), 1), 1, "1 wei loan pays 1 wei");
        assertEq(pc.flashFee(address(token), 1_111), 1);
        assertEq(pc.flashFee(address(token), 10_000), 9, "exact multiple unchanged");
        assertEq(pc.flashFee(address(token), 0), 0);
    }

    function test_zeroAmountLoan() public {
        receiver.configure(MockReceiverV2.Mode.Honest, accomplice, 0, false);
        pool.flashLoan(receiver, address(token), 0, "zero");
        assertEq(receiver.callbackCount(), 1);
        assertEq(receiver.lastFee(), 0);
        assertEq(token.balanceOf(address(pool)), SEED);
    }

    // ---------- unit: repayment failures roll back everything ----------

    function test_stealRevertsAtomically() public {
        receiver.configure(MockReceiverV2.Mode.Steal, accomplice, 0, false);
        vm.expectRevert(bytes("allow"));
        pool.flashLoan(receiver, address(token), 100_000 ether, "");
        assertEq(token.balanceOf(accomplice), 0, "accomplice got nothing");
        assertEq(token.balanceOf(address(pool)), SEED);
        assertEq(receiver.callbackCount(), 0, "callback effects rolled back");
    }

    function test_wrongMagicRevertsDespiteApproval() public {
        receiver.configure(MockReceiverV2.Mode.WrongMagic, accomplice, 0, false);
        vm.expectRevert(bytes("magic"));
        pool.flashLoan(receiver, address(token), 100_000 ether, "");
        assertEq(token.balanceOf(address(pool)), SEED);
        assertEq(token.allowance(address(receiver), address(pool)), 0, "approval rolled back");
    }

    function test_approveShortByOneReverts() public {
        receiver.configure(MockReceiverV2.Mode.ApproveShort, accomplice, 0, false);
        vm.expectRevert(bytes("allow"));
        pool.flashLoan(receiver, address(token), 100_000 ether, "");
        assertEq(token.balanceOf(address(pool)), SEED);
    }

    function test_noApproveReverts() public {
        receiver.configure(MockReceiverV2.Mode.NoApprove, accomplice, 0, false);
        vm.expectRevert(bytes("allow"));
        pool.flashLoan(receiver, address(token), 100_000 ether, "");
        assertEq(token.balanceOf(address(pool)), SEED);
    }

    function test_receiverWithoutFeeReserveReverts() public {
        MockReceiverV2 broke = new MockReceiverV2(token);
        broke.setPool(pool);
        broke.configure(MockReceiverV2.Mode.Honest, accomplice, 0, false);
        // approves amount + fee but holds only the amount: pull fails on bal
        vm.expectRevert(bytes("bal"));
        pool.flashLoan(broke, address(token), 100_000 ether, "");
        assertEq(token.balanceOf(address(pool)), SEED);
    }

    function test_eoaReceiverReverts() public {
        vm.expectRevert();
        pool.flashLoan(IFlashBorrowerV2(address(0xE0A)), address(token), 100, "");
        assertEq(token.balanceOf(address(pool)), SEED);
    }

    // ---------- unit: nested loans ----------

    function test_nestedLoanFeesSum() public {
        uint256 outer = 400_000 ether;
        uint256 inner = 300_000 ether;
        receiver.configure(MockReceiverV2.Mode.Nested, accomplice, inner, false);
        uint256 expectedFees = pool.flashFee(address(token), outer) + pool.flashFee(address(token), inner);
        pool.flashLoan(receiver, address(token), outer, "");
        assertEq(receiver.callbackCount(), 2, "outer + inner callback");
        assertEq(token.balanceOf(address(pool)), SEED + expectedFees, "both fees collected");
    }

    function test_nestedExceedingRemainingLiquidityRevertsAll() public {
        // outer drains 600k of 1M; inner wants 500k > 400k remaining
        receiver.configure(MockReceiverV2.Mode.Nested, accomplice, 500_000 ether, false);
        vm.expectRevert(bytes("liquidity"));
        pool.flashLoan(receiver, address(token), 600_000 ether, "");
        assertEq(token.balanceOf(address(pool)), SEED, "outer rolled back too");
        assertEq(receiver.callbackCount(), 0);
    }

    // ---------- unit: initiator griefing ----------

    function test_thirdPartyInitiatorGriefsUnguardedReceiver() public {
        receiver.configure(MockReceiverV2.Mode.Honest, accomplice, 0, false);
        uint256 reserveBefore = token.balanceOf(address(receiver));
        vm.prank(attacker);
        pool.flashLoan(receiver, address(token), 100_000 ether, "");
        uint256 fee = pool.flashFee(address(token), 100_000 ether);
        assertEq(receiver.lastInitiator(), attacker);
        assertEq(token.balanceOf(address(receiver)), reserveBefore - fee, "receiver paid attacker's fee");
        assertEq(token.balanceOf(attacker), 0, "attacker paid nothing");
    }

    function test_onlySelfInitiatedGuardBlocksGriefing() public {
        receiver.configure(MockReceiverV2.Mode.Honest, accomplice, 0, true);
        vm.prank(attacker);
        vm.expectRevert(bytes("initiator"));
        pool.flashLoan(receiver, address(token), 100_000 ether, "");
        // self-initiated still works
        receiver.initiate(100_000 ether);
        assertEq(receiver.lastInitiator(), address(receiver));
    }

    function test_dataPassthrough() public {
        receiver.configure(MockReceiverV2.Mode.Honest, accomplice, 0, false);
        pool.flashLoan(receiver, address(token), 1 ether, abi.encode(uint256(42), "payload"));
        assertEq(receiver.lastDataHash(), keccak256(abi.encode(uint256(42), "payload")));
    }

    // ---------- fuzz ----------

    function testFuzz_loanDeltaIsExactFee(uint256 amount) public {
        amount = bound(amount, 0, SEED);
        receiver.configure(MockReceiverV2.Mode.Honest, accomplice, 0, false);
        uint256 fee = (amount * 25) / 10_000;
        uint256 poolBefore = token.balanceOf(address(pool));
        uint256 receiverBefore = token.balanceOf(address(receiver));
        pool.flashLoan(receiver, address(token), amount, "");
        assertEq(token.balanceOf(address(pool)), poolBefore + fee, "pool delta = fee");
        assertEq(token.balanceOf(address(receiver)), receiverBefore - fee, "receiver delta = -fee");
        assertEq(receiver.poolBalanceDuring(), poolBefore - amount, "mid-callback drained");
    }

    function testFuzz_feeZeroIffDustBand(uint256 amount, uint256 feeBps) public {
        feeBps = bound(feeBps, 1, 1_000);
        amount = bound(amount, 0, 1e30);
        FlashPoolV2 p = new FlashPoolV2(token, feeBps, false, false);
        uint256 fee = p.flashFee(address(token), amount);
        assertEq(fee, (amount * feeBps) / 10_000, "floor formula");
        assertEq(fee == 0, amount * feeBps < 10_000, "free iff dust band");
    }
}

// ================= V2 patch: finding A-D regressions =================

// Guarded receiver: finding D five checks. Context (expected token /
// amount / fee) is armed by initiate() before the loan; the callback
// must match caller, initiator, token, amount, fee and a live
// one-shot context, else it reverts having approved nothing.
contract GuardedReceiverV2 is IFlashBorrowerV2 {
    MockERC20V2 public immutable token;
    address public poolAddr;
    uint256 public expectedAmount;
    uint256 public expectedFee;
    bool public active;

    constructor(MockERC20V2 token_) {
        token = token_;
    }

    function setPool(address pool_) external {
        poolAddr = pool_;
    }

    function arm(uint256 amount, uint256 fee) public {
        expectedAmount = amount;
        expectedFee = fee;
        active = true;
    }

    function initiate(uint256 amount) external returns (bool) {
        FlashPoolV2 pool = FlashPoolV2(poolAddr);
        arm(amount, pool.flashFee(address(token), amount));
        return pool.flashLoan(this, address(token), amount, "");
    }

    function onFlashLoan(address initiator, address token_, uint256 amount, uint256 fee, bytes calldata)
        external
        returns (bytes32)
    {
        require(msg.sender == poolAddr, "caller");
        require(active, "context");
        require(initiator == address(this), "initiator");
        require(token_ == address(token), "token");
        require(amount == expectedAmount, "amount");
        require(fee == expectedFee, "fee");
        active = false;
        token.approve(poolAddr, amount + fee);
        return keccak256("ERC3156FlashBorrower.onFlashLoan");
    }
}

// Unguarded receiver: approves amount + fee to whoever calls the
// callback, checking nothing. The finding D hazard, pinned.
contract UnguardedReceiverV2 is IFlashBorrowerV2 {
    MockERC20V2 public immutable token;

    constructor(MockERC20V2 token_) {
        token = token_;
    }

    function onFlashLoan(address, address, uint256 amount, uint256 fee, bytes calldata) external returns (bytes32) {
        token.approve(msg.sender, amount + fee);
        return keccak256("ERC3156FlashBorrower.onFlashLoan");
    }
}

// Fake pool: invokes a receiver callback with arbitrary parameters,
// then tries to pull the approval it may have granted.
contract FakePoolV2 {
    function attack(
        IFlashBorrowerV2 receiver,
        address initiator,
        address tokenParam,
        uint256 amount,
        uint256 fee,
        MockERC20V2 drainToken,
        uint256 drainAmount
    ) external {
        receiver.onFlashLoan(initiator, tokenParam, amount, fee, "");
        if (drainAmount > 0) {
            drainToken.transferFrom(address(receiver), address(this), drainAmount);
        }
    }
}

// Chain receiver: nested dust loans until liquidity runs out
// (finding C simultaneous-holding capacity).
contract ChainReceiverV2 is IFlashBorrowerV2 {
    MockERC20V2 public immutable token;
    FlashPoolV2 public pool;
    uint256 public loanAmount;
    uint256 public maxDepth;
    uint256 public depth;
    uint256 public maxDepthSeen;
    uint256 public minPoolBalance;
    bool public nestedFailed;

    constructor(MockERC20V2 token_) {
        token = token_;
        minPoolBalance = type(uint256).max;
    }

    function configure(FlashPoolV2 pool_, uint256 loanAmount_, uint256 maxDepth_) external {
        pool = pool_;
        loanAmount = loanAmount_;
        maxDepth = maxDepth_;
    }

    function initiate() external returns (bool) {
        return pool.flashLoan(this, address(token), loanAmount, "");
    }

    function onFlashLoan(address, address, uint256 amount, uint256 fee, bytes calldata) external returns (bytes32) {
        require(msg.sender == address(pool), "caller");
        depth++;
        if (depth > maxDepthSeen) maxDepthSeen = depth;
        uint256 bal = token.balanceOf(address(pool));
        if (bal < minPoolBalance) minPoolBalance = bal;
        if (depth < maxDepth) {
            try pool.flashLoan(this, address(token), loanAmount, "") {}
            catch {
                nestedFailed = true;
            }
        }
        depth--;
        token.approve(address(pool), amount + fee);
        return pool.CALLBACK_SUCCESS();
    }
}

contract FlashLoanV2PatchTest is Test {
    address internal attacker = address(0xA77AC);

    function _setup(uint256 taxBps, uint256 feeBps, bool ceilFee, bool checkReceived, uint256 seed)
        internal
        returns (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver)
    {
        token = new MockERC20V2(taxBps);
        pool = new FlashPoolV2(token, feeBps, ceilFee, checkReceived);
        token.mint(address(pool), seed);
        receiver = new MockReceiverV2(token);
        receiver.setPool(pool);
        receiver.configure(MockReceiverV2.Mode.Honest, address(0xACC0), 0, false);
    }

    // ---------- A: direct repay surplus, assertion is a lower bound ----------

    function testA_directRepaySurplusExact() public {
        // finding numbers: B0 = 10_000, fee 18, final 20_018 vs ghost 10_018
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(0, 18, false, false, 10_000);
        token.mint(address(receiver), 20_000);
        receiver.configure(MockReceiverV2.Mode.DirectRepay, address(0xACC0), 0, false);
        pool.flashLoan(receiver, address(token), 10_000, "");
        uint256 ghost = 10_000 + 18;
        assertEq(token.balanceOf(address(pool)), 20_018, "direct + forced pull both kept");
        assertGt(token.balanceOf(address(pool)), ghost, "equality ghost broken by surplus");
        assertGe(token.balanceOf(address(pool)), ghost, "lower bound B_final >= B0 + F holds");
        assertEq(token.balanceOf(address(receiver)), 20_000 + 10_000 - 10_000 - 10_018, "receiver paid principal twice");
    }

    function testFuzzA_directRepayLowerBound(uint256 amount) public {
        amount = bound(amount, 0, 50_000);
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(0, 25, false, false, 100_000);
        token.mint(address(receiver), 1_000_000);
        receiver.configure(MockReceiverV2.Mode.DirectRepay, address(0xACC0), 0, false);
        uint256 fee = pool.flashFee(address(token), amount);
        pool.flashLoan(receiver, address(token), amount, "");
        // final = B0 + F + direct, direct = amount here
        assertEq(token.balanceOf(address(pool)), 100_000 + fee + amount, "exact with direct");
        assertGe(token.balanceOf(address(pool)), 100_000 + fee, "lower bound");
    }

    // ---------- B: fee-on-transfer eats principal when t > f ----------

    function testB_taxExceedsFeeEatsPrincipal() public {
        // t = 100 bps, f = 25 bps, A = 100_000, F = 250
        // receiver received 99_000; pool pull delivers 100_250 - 1_002
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(100, 25, false, false, 1_000_000);
        token.mint(address(receiver), 10_000);
        pool.flashLoan(receiver, address(token), 100_000, "");
        assertEq(receiver.ownBalanceDuring(), 10_000 + 99_000, "receiver received = A - taxOut");
        assertEq(token.balanceOf(address(pool)), 999_248, "pool delta = F - taxIn = -752");
        assertLt(token.balanceOf(address(pool)), 1_000_000, "t > f: principal eaten");
    }

    function testB_taxEqualsFeeZeroDelta() public {
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(25, 25, false, false, 1_000_000);
        token.mint(address(receiver), 10_000);
        pool.flashLoan(receiver, address(token), 100_000, "");
        assertEq(token.balanceOf(address(pool)), 1_000_000, "t == f: delta 0 at this scale");
    }

    function testB_taxBelowFeeGainsLessThanFee() public {
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(10, 25, false, false, 1_000_000);
        token.mint(address(receiver), 10_000);
        pool.flashLoan(receiver, address(token), 100_000, "");
        assertEq(token.balanceOf(address(pool)), 1_000_150, "delta = 250 - 100 = 150 < F");
    }

    function testB_checkReceivedRejectsTaxToken() public {
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(100, 25, false, true, 1_000_000);
        token.mint(address(receiver), 10_000);
        vm.expectRevert(bytes("received"));
        pool.flashLoan(receiver, address(token), 100_000, "");
        assertEq(token.balanceOf(address(pool)), 1_000_000, "atomic: pool whole");
        assertEq(token.balanceOf(address(receiver)), 10_000, "atomic: receiver whole");
    }

    function testB_checkReceivedPassesStandardToken() public {
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(0, 25, false, true, 1_000_000);
        token.mint(address(receiver), 10_000);
        pool.flashLoan(receiver, address(token), 100_000, "");
        assertEq(token.balanceOf(address(pool)), 1_000_250, "standard token: B0 + F");
    }

    function testFuzzB_deltaFormula(uint256 taxBps, uint256 feeBps, uint256 amount) public {
        taxBps = bound(taxBps, 0, 500);
        feeBps = bound(feeBps, 0, 500);
        amount = bound(amount, 1, 200_000);
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(taxBps, feeBps, false, false, 1_000_000);
        token.mint(address(receiver), 1_000_000);
        uint256 fee = (amount * feeBps) / 10_000;
        uint256 taxIn = ((amount + fee) * taxBps) / 10_000;
        pool.flashLoan(receiver, address(token), amount, "");
        // delta B = F - taxIn exactly; sign flips when taxIn crosses F
        assertEq(token.balanceOf(address(pool)), 1_000_000 + fee - taxIn, "delta formula");
        assertEq(receiver.ownBalanceDuring(), 1_000_000 + amount - (amount * taxBps) / 10_000, "receiver received");
        if (taxIn > fee) assertLt(token.balanceOf(address(pool)), 1_000_000, "t>f eats principal");
    }

    // ---------- C: dust capacity bounds ----------

    function testC_serialDustCapacity() public {
        // b = 9, d = 1111, N = 20: serial volume 22_220 at zero fee
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(0, 9, false, false, 1_000_000);
        for (uint256 i = 0; i < 20; i++) {
            pool.flashLoan(receiver, address(token), 1_111, "");
        }
        assertEq(token.balanceOf(address(pool)), 1_000_000, "20 dust loans, zero total fee");
        // same volume as one loan pays 19; F_min bound ceil(9*22220/10000)-20 = 0
        assertEq(pool.flashFee(address(token), 22_220), 19, "single loan fee");
        uint256 fMin = (uint256(9) * 22_220 + 9_999) / 10_000;
        assertEq(fMin > 20 ? fMin - 20 : 0, 0, "F_min bound = 0, achieved serially");
    }

    function testFuzzC_dustThresholdPigeonhole(uint256 feeBps, uint256 n) public {
        feeBps = bound(feeBps, 1, 1_000);
        n = bound(n, 1, 16);
        uint256 d = 9_999 / feeBps; // max zero-fee amount
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(0, feeBps, false, false, n * d + d + 1);
        assertEq(pool.flashFee(address(token), d), 0, "fee(d) = 0");
        assertGe(pool.flashFee(address(token), d + 1), 1, "fee(d+1) >= 1");
        // serial capacity: N loans of d, cumulative N*d, zero fee
        for (uint256 i = 0; i < n; i++) {
            pool.flashLoan(receiver, address(token), d, "");
        }
        assertEq(token.balanceOf(address(pool)), n * d + d + 1, "serial N*d at zero fee");
        // pigeonhole: N*d + 1 split into N loans always pays >= 1
        // balanced split: one loan of d+1, rest d
        uint256 balancedFee = pool.flashFee(address(token), d + 1) + (n - 1) * pool.flashFee(address(token), d);
        assertGe(balancedFee, 1, "balanced split of N*d+1 pays");
        // skewed split: one loan of N*d+1
        assertGe(pool.flashFee(address(token), n * d + 1), 1, "skewed split pays");
        // finding lower bound F >= max(0, ceil(bA/10000) - N) for A = N*d+1
        // (bound, not always tight: b=5000, A=3, N=2 gives bound 0, true min 1)
        uint256 ceilTerm = (feeBps * (n * d + 1) + 9_999) / 10_000;
        uint256 bound_ = ceilTerm > n ? ceilTerm - n : 0;
        assertLe(bound_, balancedFee, "F_min is a lower bound");
    }

    function testC_simultaneousNestedCapacity() public {
        // L0 = 5*d + 500, d = 1111: at most 5 dust loans outstanding
        uint256 d = 1_111;
        MockERC20V2 token = new MockERC20V2(0);
        FlashPoolV2 pool = new FlashPoolV2(token, 9, false, false);
        token.mint(address(pool), 5 * d + 500);
        ChainReceiverV2 chain = new ChainReceiverV2(token);
        chain.configure(pool, d, 10);
        chain.initiate();
        assertEq(chain.maxDepthSeen(), 5, "5 simultaneous dust loans");
        assertTrue(chain.nestedFailed(), "6th nested loan hit liquidity");
        assertEq(chain.minPoolBalance(), 500, "outstanding capped at L0 - 500 = 5d");
        assertLe(5 * d, 5 * d + 500, "simultaneous A <= L0");
        assertEq(token.balanceOf(address(pool)), 5 * d + 500, "all repaid, zero fee");
    }

    function testFuzzC_simultaneousBound(uint256 k, uint256 remainder) public {
        uint256 d = 1_111;
        k = bound(k, 1, 8);
        remainder = bound(remainder, 0, d - 1);
        MockERC20V2 token = new MockERC20V2(0);
        FlashPoolV2 pool = new FlashPoolV2(token, 9, false, false);
        uint256 l0 = k * d + remainder;
        token.mint(address(pool), l0);
        ChainReceiverV2 chain = new ChainReceiverV2(token);
        chain.configure(pool, d, 16);
        chain.initiate();
        assertEq(chain.maxDepthSeen(), k, "depth = floor(L0 / d)");
        assertEq(chain.minPoolBalance(), remainder, "outstanding = k*d <= L0");
        assertEq(token.balanceOf(address(pool)), l0, "repaid whole");
    }

    function testC_ceilFeePerLoanAtLeastOne() public {
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(0, 9, true, false, 1_000_000);
        token.mint(address(receiver), 1_000);
        assertEq(pool.flashFee(address(token), 1), 1, "1 wei loan, fee 1 wei = 100%");
        for (uint256 i = 0; i < 20; i++) {
            pool.flashLoan(receiver, address(token), 1, "");
        }
        assertEq(token.balanceOf(address(pool)), 1_000_020, "N=20 positive loans, F = 20 >= N");
    }

    function testFuzzC_ceilTotalFeeAtLeastN(uint256 n, uint256 amount) public {
        n = bound(n, 1, 32);
        amount = bound(amount, 1, 1_000);
        (MockERC20V2 token, FlashPoolV2 pool, MockReceiverV2 receiver) = _setup(0, 9, true, false, 1_000_000);
        token.mint(address(receiver), 1_000_000);
        uint256 perLoan = pool.flashFee(address(token), amount);
        assertGe(perLoan, 1, "ceil: every positive loan pays >= 1");
        for (uint256 i = 0; i < n; i++) {
            pool.flashLoan(receiver, address(token), amount, "");
        }
        assertEq(token.balanceOf(address(pool)), 1_000_000 + n * perLoan, "total fee exact");
        assertGe(n * perLoan, n, "F >= N");
    }

    // ---------- D: fake callback zero authorization, injection ----------

    function _guarded() internal returns (MockERC20V2 token, FlashPoolV2 pool, GuardedReceiverV2 guarded) {
        token = new MockERC20V2(0);
        pool = new FlashPoolV2(token, 25, false, false);
        token.mint(address(pool), 1_000_000);
        guarded = new GuardedReceiverV2(token);
        guarded.setPool(address(pool));
        token.mint(address(guarded), 10_000);
    }

    function testD_fakeCallbackDirectZeroAuth() public {
        (MockERC20V2 token,, GuardedReceiverV2 guarded) = _guarded();
        vm.prank(attacker);
        vm.expectRevert(bytes("caller"));
        guarded.onFlashLoan(attacker, address(token), 100_000, 250, "");
        assertEq(token.allowance(address(guarded), attacker), 0, "zero authorization");
        assertEq(token.balanceOf(address(guarded)), 10_000, "balance untouched");
    }

    function testD_fakePoolZeroAuthNoDrain() public {
        (MockERC20V2 token,, GuardedReceiverV2 guarded) = _guarded();
        FakePoolV2 fake = new FakePoolV2();
        vm.expectRevert(bytes("caller"));
        fake.attack(guarded, address(fake), address(token), 100_000, 250, token, 100_250);
        assertEq(token.allowance(address(guarded), address(fake)), 0, "zero authorization");
        assertEq(token.balanceOf(address(fake)), 0, "nothing drained");
        assertEq(token.balanceOf(address(guarded)), 10_000, "balance untouched");
    }

    function testD_unguardedFakeCallbackDrains() public {
        MockERC20V2 token = new MockERC20V2(0);
        UnguardedReceiverV2 unguarded = new UnguardedReceiverV2(token);
        token.mint(address(unguarded), 50_000);
        FakePoolV2 fake = new FakePoolV2();
        // no loan ever happened; callback alone manufactures approval
        fake.attack(unguarded, address(fake), address(token), 40_000, 100, token, 40_100);
        assertEq(token.balanceOf(address(fake)), 40_100, "unguarded receiver drained by fake callback");
        assertEq(token.balanceOf(address(unguarded)), 9_900, "reserve gone");
    }

    function testD_injectionChecksIsolated() public {
        // caller satisfied (fake is the configured pool), context armed
        // for 1_000 / fee 2; each injected field dies on its own check
        (MockERC20V2 token,, GuardedReceiverV2 guarded) = _guarded();
        FakePoolV2 fake = new FakePoolV2();
        guarded.setPool(address(fake));
        MockERC20V2 other = new MockERC20V2(0);

        guarded.arm(1_000, 2);
        vm.expectRevert(bytes("token"));
        fake.attack(guarded, address(guarded), address(other), 1_000, 2, token, 1_002);
        assertEq(token.allowance(address(guarded), address(fake)), 0, "token injection: zero auth");

        guarded.arm(1_000, 2);
        vm.expectRevert(bytes("amount"));
        fake.attack(guarded, address(guarded), address(token), 100_000, 2, token, 100_002);
        assertEq(token.allowance(address(guarded), address(fake)), 0, "amount injection: zero auth");

        guarded.arm(1_000, 2);
        vm.expectRevert(bytes("fee"));
        fake.attack(guarded, address(guarded), address(token), 1_000, 999, token, 1_999);
        assertEq(token.allowance(address(guarded), address(fake)), 0, "fee injection: zero auth");

        guarded.arm(1_000, 2);
        vm.expectRevert(bytes("initiator"));
        fake.attack(guarded, attacker, address(token), 1_000, 2, token, 1_002);
        assertEq(token.allowance(address(guarded), address(fake)), 0, "initiator injection: zero auth");
        assertEq(token.balanceOf(address(guarded)), 10_000, "balance untouched throughout");
    }

    function testD_noContextAndReplayRejected() public {
        (MockERC20V2 token, FlashPoolV2 pool, GuardedReceiverV2 guarded) = _guarded();
        // third-party initiated loan: no armed context, callback dies
        vm.prank(attacker);
        vm.expectRevert(bytes("context"));
        pool.flashLoan(guarded, address(token), 100_000, "");
        assertEq(token.balanceOf(address(pool)), 1_000_000, "pool whole");
        // honest self-initiated loan works, context consumed one-shot
        guarded.initiate(100_000);
        assertEq(token.balanceOf(address(pool)), 1_000_250, "B0 + F");
        assertFalse(guarded.active(), "context consumed");
        // replayed callback from the real pool now dies on context
        vm.prank(address(pool));
        vm.expectRevert(bytes("context"));
        guarded.onFlashLoan(address(guarded), address(token), 100_000, 250, "");
        assertEq(token.allowance(address(guarded), address(pool)), 0, "no residue approval");
    }
}
