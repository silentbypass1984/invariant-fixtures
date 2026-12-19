// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @notice Minimal restaking + slashing + queued-withdrawal invariant harness, V2.
/// @dev SIMPLIFIED MODEL, not EigenLayer itself. Mechanics kept:
///      - Stake is pooled per operator. Deposit mints operator shares at
///        the current price (shares = amount * totalShares / totalAssets,
///        floor; first deposit 1:1). Choosing an operator IS the
///        delegation; redelegate moves value between operators at both
///        prices in one transaction.
///      - An operator registers with an AVS. Only the AVS may slash a
///        registered operator, by bps of the operator's pooled assets;
///        slashed assets leave to a sink. Share count does not change,
///        so every share's claim scales down by (1 - bps) up to floor
///        dust: slashing is socialized pro-rata over the operator's
///        delegators, and over nobody else.
///      - Withdrawals are queued: queueWithdrawal escrows the user's
///        shares inside the operator's share supply (they keep bearing
///        price risk), and completeWithdrawal pays
///        shares * totalAssets / totalShares only after WITHDRAWAL_DELAY.
///        A slash landing during the delay therefore still hits the
///        queued withdrawal. There is no way to exit ahead of a slash
///        by queueing early; the queue is a delay, not an escape.
///      - Deregistration is not instant escape either: after
///        deregisterAVS the operator stays slashable for DEREG_DELAY.
///      Pinned boundaries: complete at exactly start+delay succeeds,
///      one second earlier reverts; slash at exactly
///      deregisteredAt+DEREG_DELAY reverts, one second earlier lands;
///      100% slash zeroes the operator, queued completions then pay 0,
///      and fresh deposits into a zero-asset operator with shares
///      outstanding revert (dead operator, price undefined) instead of
///      silently diluting or resurrecting it; share price never exceeds
///      1 (starts at 1, slash only lowers it, deposits/redelegations
///      mint at least one share per wei while price <= 1, floored
///      payouts never push it back above 1), so the zero-share deposit
///      guard is unreachable defense-in-depth and dust deposits always
///      mint at least their amount in shares; dust queued shares can
///      complete for 0 after a deep slash (floor), shares still burned;
///      redelegate conserves total assets exactly and never increases
///      the mover's claim (two floors of dust at most); a fully exited
///      operator restarts cleanly at 1:1.
///      V2 (post-review) adds four pinned surfaces:
///      A. Integer exposure is non-monotone: with A=S=q=2 queued and a
///         6666bps slash, an intervening deposit of 2/3/4 makes the
///         queued claim drop by exactly 1/2/1. The continuous model
///         says exposure is deposit-invariant; floors break that.
///         Exposure is also carried to completeWithdrawal, not frozen
///         at delay expiry: a slash after expiry but before completion
///         still hits.
///      B. Reward injection (assets grow, shares do not) breaks the
///         price<=1 proof first: first deposit 1 + reward 99 leaves
///         A=100,S=1 and a later deposit of 99 mints 0 shares. The
///         exact repair bound to mint at least m shares is
///         x >= ceil(m*A/S), enforced via depositWithMinShares; any
///         fixed virtual offset is defeated by unbounded injection.
///      C. Endpoint open/closed decides the deregistration race: slash
///         is slashable for t < E (E=deregisteredAt+DEREG_DELAY) and
///         reverts at t=E, while completion succeeds at exactly
///         start+WITHDRAWAL_DELAY. Completing before the slash window
///         closes is possible iff W-D < t_d-t_q; at equality the two
///         endpoints coincide and there is no race (slash already dead).
///      D. Partial allocation: whole-pool bps scaling fails first.
///         With allocation magnitude w and total allocated magnitude H
///         (bps, w<=H) and slash magnitude alpha<=H, the asset delta is
///         dA = A*alpha*w/H^2 (bps cancel: A*aBps*wBps/HBps^2), not
///         alpha of the whole pool and not the naive alpha*w/H share.
///      Differences from EigenLayer: one AVS allocation magnitude only
///      (no unique stake / operator sets / multi-AVS sets), rewards are
///      a bare injection (no distribution accounting), no veto
///      committee, token is a plain mock (no fee-on-transfer /
///      rebasing), and operator/AVS identities are plain addresses.

contract MockERC20 {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) allowance[from][msg.sender] = allowed - amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

contract RestakingPool {
    uint256 public constant WITHDRAWAL_DELAY = 7 days;
    uint256 public constant DEREG_DELAY = 7 days;

    MockERC20 public immutable token;
    address public immutable avs;
    address public immutable sink;

    struct OperatorState {
        uint256 totalAssets;
        uint256 totalShares; // includes queued shares: they still bear slash risk
        uint256 queuedShares;
        bool registered;
        uint256 deregisteredAt; // 0 = never deregistered
        uint256 allocW; // this AVS allocation magnitude, bps
        uint256 allocH; // total allocated magnitude, bps, allocW <= allocH
    }

    struct Withdrawal {
        address owner;
        address operator;
        uint256 shares;
        uint256 start;
        bool completed;
    }

    mapping(address => OperatorState) public operators;
    mapping(address => mapping(address => uint256)) public userShares; // user => operator => shares
    Withdrawal[] public withdrawals;

    event Deposited(address indexed user, address indexed operator, uint256 amount, uint256 shares);
    event Redelegated(address indexed user, address indexed from, address indexed to, uint256 shares, uint256 value);
    event Queued(uint256 indexed id, address indexed user, address indexed operator, uint256 shares);
    event Completed(uint256 indexed id, address indexed user, uint256 payout);
    event Slashed(address indexed operator, uint256 bps, uint256 amount);
    event Registered(address indexed operator);
    event Deregistered(address indexed operator, uint256 at);
    event RewardInjected(address indexed operator, uint256 amount);
    event AllocationSet(address indexed operator, uint256 w, uint256 h);
    event AllocationSlashed(address indexed operator, uint256 alphaBps, uint256 amount);

    error ZeroAmount();
    error ZeroShares();
    error DeadOperator();
    error InsufficientShares();
    error NotAVS();
    error NotSlashable();
    error BadBps();
    error AlreadyRegistered();
    error NotRegistered();
    error SameOperator();
    error NotOwner();
    error AlreadyCompleted();
    error TooEarly();
    error BelowMinShares();
    error BadAllocation();

    constructor(MockERC20 _token, address _avs, address _sink) {
        token = _token;
        avs = _avs;
        sink = _sink;
    }

    function registerAVS() external {
        OperatorState storage op = operators[msg.sender];
        if (op.registered) revert AlreadyRegistered();
        op.registered = true;
        op.deregisteredAt = 0;
        emit Registered(msg.sender);
    }

    function deregisterAVS() external {
        OperatorState storage op = operators[msg.sender];
        if (!op.registered) revert NotRegistered();
        op.registered = false;
        op.deregisteredAt = block.timestamp;
        emit Deregistered(msg.sender, block.timestamp);
    }

    function isSlashable(address operator) public view returns (bool) {
        OperatorState storage op = operators[operator];
        if (op.registered) return true;
        return op.deregisteredAt != 0 && block.timestamp < op.deregisteredAt + DEREG_DELAY;
    }

    function deposit(address operator, uint256 amount) external returns (uint256 shares) {
        if (amount == 0) revert ZeroAmount();
        OperatorState storage op = operators[operator];
        if (op.totalShares == 0) {
            shares = amount; // first deposit 1:1; leftover dust socializes to it
        } else {
            if (op.totalAssets == 0) revert DeadOperator();
            shares = (amount * op.totalShares) / op.totalAssets;
            if (shares == 0) revert ZeroShares();
        }
        token.transferFrom(msg.sender, address(this), amount);
        op.totalAssets += amount;
        op.totalShares += shares;
        userShares[msg.sender][operator] += shares;
        emit Deposited(msg.sender, operator, amount, shares);
    }

    /// @notice Move stake between operators at both prices atomically.
    /// @dev Assets leave `from` and enter `to` in the same transaction;
    ///      the mover's claim can only stay equal or lose floor dust.
    function redelegate(address from, address to, uint256 shares) external returns (uint256 value) {
        if (from == to) revert SameOperator();
        if (shares == 0) revert ZeroShares();
        if (userShares[msg.sender][from] < shares) revert InsufficientShares();
        OperatorState storage opFrom = operators[from];
        OperatorState storage opTo = operators[to];
        value = (shares * opFrom.totalAssets) / opFrom.totalShares;
        if (value == 0) revert ZeroAmount();
        uint256 sharesTo;
        if (opTo.totalShares == 0) {
            sharesTo = value;
        } else {
            if (opTo.totalAssets == 0) revert DeadOperator();
            sharesTo = (value * opTo.totalShares) / opTo.totalAssets;
            if (sharesTo == 0) revert ZeroShares();
        }
        userShares[msg.sender][from] -= shares;
        opFrom.totalShares -= shares;
        opFrom.totalAssets -= value;
        opTo.totalAssets += value;
        opTo.totalShares += sharesTo;
        userShares[msg.sender][to] += sharesTo;
        emit Redelegated(msg.sender, from, to, shares, value);
    }

    function queueWithdrawal(address operator, uint256 shares) external returns (uint256 id) {
        if (shares == 0) revert ZeroShares();
        if (userShares[msg.sender][operator] < shares) revert InsufficientShares();
        userShares[msg.sender][operator] -= shares;
        operators[operator].queuedShares += shares;
        id = withdrawals.length;
        withdrawals.push(
            Withdrawal({
                owner: msg.sender, operator: operator, shares: shares, start: block.timestamp, completed: false
            })
        );
        emit Queued(id, msg.sender, operator, shares);
    }

    function completeWithdrawal(uint256 id) external returns (uint256 payout) {
        Withdrawal storage w = withdrawals[id];
        if (w.owner != msg.sender) revert NotOwner();
        if (w.completed) revert AlreadyCompleted();
        if (block.timestamp < w.start + WITHDRAWAL_DELAY) revert TooEarly();
        OperatorState storage op = operators[w.operator];
        payout = (w.shares * op.totalAssets) / op.totalShares;
        w.completed = true;
        op.queuedShares -= w.shares;
        op.totalShares -= w.shares;
        op.totalAssets -= payout;
        if (payout > 0) token.transfer(msg.sender, payout);
        emit Completed(id, msg.sender, payout);
    }

    /// @notice Slash bps of the operator's pooled assets to the sink.
    /// @dev Share supply is untouched, so the loss is socialized
    ///      pro-rata over all shares including queued withdrawals.
    function slash(address operator, uint256 bps) external returns (uint256 amount) {
        if (msg.sender != avs) revert NotAVS();
        if (bps == 0 || bps > 10_000) revert BadBps();
        if (!isSlashable(operator)) revert NotSlashable();
        OperatorState storage op = operators[operator];
        amount = (op.totalAssets * bps) / 10_000;
        op.totalAssets -= amount;
        if (amount > 0) token.transfer(sink, amount);
        emit Slashed(operator, bps, amount);
    }

    /// @notice Reward injection: assets grow, shares do not. This is
    ///         the step that breaks the V1 price<=1 proof.
    function injectReward(address operator, uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        token.transferFrom(msg.sender, address(this), amount);
        operators[operator].totalAssets += amount;
        emit RewardInjected(operator, amount);
    }

    /// @notice Exact minimum deposit to mint at least m shares at the
    ///         current price: floor(x*S/A) >= m iff x >= ceil(m*A/S).
    function minDepositForShares(address operator, uint256 m) public view returns (uint256) {
        OperatorState storage op = operators[operator];
        if (op.totalShares == 0) return m; // first deposit mints 1:1
        if (op.totalAssets == 0) revert DeadOperator();
        return (m * op.totalAssets + op.totalShares - 1) / op.totalShares;
    }

    /// @notice Deposit guarded by a minimum minted-share bound: the
    ///         repair for reward-inflated prices. Reverts instead of
    ///         silently minting fewer shares than the caller accepted.
    function depositWithMinShares(address operator, uint256 amount, uint256 minShares)
        external
        returns (uint256 shares)
    {
        if (amount == 0) revert ZeroAmount();
        OperatorState storage op = operators[operator];
        if (op.totalShares == 0) {
            shares = amount;
        } else {
            if (op.totalAssets == 0) revert DeadOperator();
            shares = (amount * op.totalShares) / op.totalAssets;
        }
        if (shares < minShares) revert BelowMinShares();
        if (shares == 0) revert ZeroShares();
        token.transferFrom(msg.sender, address(this), amount);
        op.totalAssets += amount;
        op.totalShares += shares;
        userShares[msg.sender][operator] += shares;
        emit Deposited(msg.sender, operator, amount, shares);
    }

    /// @notice Shares a fixed virtual-offset vault would mint. Any
    ///         fixed (vA, vS) is defeated by unbounded reward
    ///         injection: choose A large enough and this returns 0.
    function virtualMint(uint256 x, uint256 a, uint256 s, uint256 vA, uint256 vS) public pure returns (uint256) {
        return (x * (s + vS)) / (a + vA);
    }

    function setAllocation(uint256 wBps, uint256 hBps) external {
        if (hBps == 0 || hBps > 10_000 || wBps > hBps) revert BadAllocation();
        OperatorState storage op = operators[msg.sender];
        op.allocW = wBps;
        op.allocH = hBps;
        emit AllocationSet(msg.sender, wBps, hBps);
    }

    /// @notice Allocation-accounted slash delta:
    ///         dA = A * alpha * w / H^2 with alpha,w,H as fractions;
    ///         in bps the scale cancels to A*aBps*wBps/HBps^2.
    ///         alpha <= H keeps dA <= A*w/H <= A.
    function allocationSlashDelta(address operator, uint256 alphaBps) public view returns (uint256) {
        OperatorState storage op = operators[operator];
        if (op.allocH == 0 || alphaBps > op.allocH) revert BadAllocation();
        return (op.totalAssets * alphaBps * op.allocW) / (op.allocH * op.allocH);
    }

    function slashAllocated(address operator, uint256 alphaBps) external returns (uint256 amount) {
        if (msg.sender != avs) revert NotAVS();
        if (!isSlashable(operator)) revert NotSlashable();
        amount = allocationSlashDelta(operator, alphaBps);
        operators[operator].totalAssets -= amount;
        if (amount > 0) token.transfer(sink, amount);
        emit AllocationSlashed(operator, alphaBps, amount);
    }

    function claimOf(address user, address operator) public view returns (uint256) {
        OperatorState storage op = operators[operator];
        if (op.totalShares == 0) return 0;
        return (userShares[user][operator] * op.totalAssets) / op.totalShares;
    }

    function withdrawalsLength() external view returns (uint256) {
        return withdrawals.length;
    }
}

contract RestakingHandler is Test {
    RestakingPool public pool;
    MockERC20 public token;
    address public avs;
    address[3] public users;
    address[2] public ops;

    uint256 public ghostIn;
    uint256 public ghostOut;
    uint256 public ghostSlashed;
    uint256 public badSuccess; // actions that must never succeed

    constructor(RestakingPool _pool, MockERC20 _token, address _avs, address[3] memory _users, address[2] memory _ops) {
        pool = _pool;
        token = _token;
        avs = _avs;
        users = _users;
        ops = _ops;
    }

    function deposit(uint256 userSeed, uint256 opSeed, uint256 amount) external {
        address user = users[userSeed % 3];
        address op = ops[opSeed % 2];
        amount = bound(amount, 1, 1e21);
        token.mint(user, amount);
        vm.startPrank(user);
        token.approve(address(pool), amount);
        try pool.deposit(op, amount) {
            ghostIn += amount;
        } catch {}
        vm.stopPrank();
    }

    function queue(uint256 userSeed, uint256 opSeed, uint256 shares) external {
        address user = users[userSeed % 3];
        address op = ops[opSeed % 2];
        uint256 bal = pool.userShares(user, op);
        if (bal == 0) return;
        shares = bound(shares, 1, bal);
        vm.prank(user);
        try pool.queueWithdrawal(op, shares) {}
        catch {
            badSuccess++; // queueing owned shares must always work
        }
    }

    function complete(uint256 idSeed) external {
        uint256 n = pool.withdrawalsLength();
        if (n == 0) return;
        uint256 id = idSeed % n;
        (address owner,,, uint256 start, bool completed) = pool.withdrawals(id);
        vm.prank(owner);
        try pool.completeWithdrawal(id) returns (uint256 payout) {
            ghostOut += payout;
            if (completed || block.timestamp < start + pool.WITHDRAWAL_DELAY()) badSuccess++;
        } catch {}
    }

    function slash(uint256 opSeed, uint256 bps, bool asAvs) external {
        address op = ops[opSeed % 2];
        bps = bound(bps, 1, 10_000);
        bool slashable = pool.isSlashable(op);
        vm.prank(asAvs ? avs : users[0]);
        try pool.slash(op, bps) returns (uint256 amount) {
            ghostSlashed += amount;
            if (!asAvs || !slashable) badSuccess++;
        } catch {}
    }

    function redelegate(uint256 userSeed, uint256 shares) external {
        address user = users[userSeed % 3];
        uint256 bal = pool.userShares(user, ops[0]);
        if (bal == 0) return;
        shares = bound(shares, 1, bal);
        vm.prank(user);
        try pool.redelegate(ops[0], ops[1], shares) {} catch {}
    }

    function toggleRegistration(uint256 opSeed) external {
        address op = ops[opSeed % 2];
        (,,, bool registered,,,) = pool.operators(op);
        vm.prank(op);
        if (registered) {
            try pool.deregisterAVS() {} catch {}
        } else {
            try pool.registerAVS() {} catch {}
        }
    }

    function injectReward(uint256 opSeed, uint256 amount) external {
        address op = ops[opSeed % 2];
        amount = bound(amount, 1, 1e21);
        token.mint(address(this), amount);
        token.approve(address(pool), amount);
        try pool.injectReward(op, amount) {
            ghostIn += amount;
        } catch {}
    }

    function warp(uint256 dt) external {
        vm.warp(block.timestamp + bound(dt, 1, 30 days));
    }
}

contract RestakingInvariantTest is StdInvariant, Test {
    MockERC20 token;
    RestakingPool pool;
    RestakingHandler handler;
    address avs = makeAddr("avs");
    address sink = makeAddr("sink");
    address[3] users = [makeAddr("alice"), makeAddr("bob"), makeAddr("carol")];
    address[2] ops = [makeAddr("op1"), makeAddr("op2")];

    function setUp() public {
        token = new MockERC20();
        pool = new RestakingPool(token, avs, sink);
        handler = new RestakingHandler(pool, token, avs, users, ops);
        for (uint256 i = 0; i < 2; i++) {
            vm.prank(ops[i]);
            pool.registerAVS();
        }
        targetContract(address(handler));
    }

    function _deposit(address user, address op, uint256 amount) internal returns (uint256) {
        token.mint(user, amount);
        vm.startPrank(user);
        token.approve(address(pool), amount);
        uint256 shares = pool.deposit(op, amount);
        vm.stopPrank();
        return shares;
    }

    // ---------- invariants ----------

    /// Pool balance is exactly deposits - payouts - slashed, and equals
    /// the sum of operator asset pools. No leak, no double count.
    function invariant_conservation() public view {
        uint256 sumAssets;
        for (uint256 i = 0; i < 2; i++) {
            (uint256 assets,,,,,,) = pool.operators(ops[i]);
            sumAssets += assets;
        }
        assertEq(token.balanceOf(address(pool)), sumAssets);
        assertEq(sumAssets, handler.ghostIn() - handler.ghostOut() - handler.ghostSlashed());
        assertEq(token.balanceOf(sink), handler.ghostSlashed());
    }

    /// Operator share supply is exactly user shares plus queued shares.
    function invariant_operatorSharesReconcile() public view {
        for (uint256 i = 0; i < 2; i++) {
            (, uint256 totalShares, uint256 queued,,,,) = pool.operators(ops[i]);
            uint256 sum = queued;
            for (uint256 j = 0; j < 3; j++) {
                sum += pool.userShares(users[j], ops[i]);
            }
            assertEq(totalShares, sum);
        }
    }

    /// Sum of floored claims (users + queued) never exceeds operator
    /// assets and falls short by at most one wei per claimant.
    function invariant_claimsBoundedByAssets() public view {
        for (uint256 i = 0; i < 2; i++) {
            (uint256 assets, uint256 totalShares, uint256 queued,,,,) = pool.operators(ops[i]);
            if (totalShares == 0) continue;
            uint256 sumClaims = (queued * assets) / totalShares;
            for (uint256 j = 0; j < 3; j++) {
                sumClaims += pool.claimOf(users[j], ops[i]);
            }
            assertLe(sumClaims, assets);
            assertGe(sumClaims + 4, assets);
        }
    }

    function invariant_noBadSuccess() public view {
        assertEq(handler.badSuccess(), 0);
    }

    // ---------- unit / directed ----------

    function test_queuedWithdrawalStillSlashedDuringDelay() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 1000);
        vm.prank(avs);
        pool.slash(ops[0], 5000); // 50% lands during the delay
        vm.warp(block.timestamp + pool.WITHDRAWAL_DELAY());
        vm.prank(users[0]);
        uint256 payout = pool.completeWithdrawal(id);
        assertEq(payout, 500); // queueing early is not an escape
    }

    function test_completeBoundaryExactDelay() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 1000);
        vm.warp(block.timestamp + pool.WITHDRAWAL_DELAY() - 1);
        vm.prank(users[0]);
        vm.expectRevert(RestakingPool.TooEarly.selector);
        pool.completeWithdrawal(id);
        vm.warp(block.timestamp + 1);
        vm.prank(users[0]);
        assertEq(pool.completeWithdrawal(id), 1000);
    }

    function test_slashProRataUnequalDelegators() public {
        _deposit(users[0], ops[0], 3000);
        _deposit(users[1], ops[0], 1000);
        _deposit(users[2], ops[1], 1000); // other operator untouched
        vm.prank(avs);
        uint256 amount = pool.slash(ops[0], 2500);
        assertEq(amount, 1000);
        assertEq(pool.claimOf(users[0], ops[0]), 2250);
        assertEq(pool.claimOf(users[1], ops[0]), 750);
        assertEq(pool.claimOf(users[2], ops[1]), 1000);
        assertEq(token.balanceOf(sink), 1000);
    }

    function test_fullSlashZeroesAndKillsOperator() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 400);
        vm.prank(avs);
        pool.slash(ops[0], 10_000);
        assertEq(pool.claimOf(users[0], ops[0]), 0);
        vm.warp(block.timestamp + pool.WITHDRAWAL_DELAY());
        vm.prank(users[0]);
        assertEq(pool.completeWithdrawal(id), 0); // pays 0, shares burned
        // Fresh deposit into zero-asset operator with shares outstanding reverts.
        token.mint(users[1], 100);
        vm.startPrank(users[1]);
        token.approve(address(pool), 100);
        vm.expectRevert(RestakingPool.DeadOperator.selector);
        pool.deposit(ops[0], 100);
        vm.stopPrank();
    }

    function test_dustSharesSlashToZeroClaim() public {
        _deposit(users[0], ops[0], 1_000_000);
        _deposit(users[1], ops[0], 3); // 3 shares
        vm.prank(avs);
        pool.slash(ops[0], 9999); // leaves ~100 wei over ~1e6 shares
        assertEq(pool.claimOf(users[1], ops[0]), 0); // dust claim floored away
        assertGt(pool.claimOf(users[0], ops[0]), 0);
    }

    function test_priceNeverAboveOneDustDepositMintsAtLeastAmount() public {
        _deposit(users[0], ops[0], 3);
        _deposit(users[1], ops[0], 3);
        vm.prank(avs);
        pool.slash(ops[0], 5000); // assets 3, shares 6, price 0.5
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 3);
        vm.warp(block.timestamp + pool.WITHDRAWAL_DELAY());
        vm.prank(users[0]);
        assertEq(pool.completeWithdrawal(id), 1); // leaves 2 assets / 3 shares
        (uint256 assets, uint256 shares,,,,,) = pool.operators(ops[0]);
        assertLe(assets, shares); // price <= 1 survives floored payout
        uint256 minted = _deposit(users[2], ops[0], 1); // 1 wei dust deposit
        assertGe(minted, 1); // zero-share deposit is unreachable here
        (assets, shares,,,,,) = pool.operators(ops[0]);
        assertLe(assets, shares);
    }

    function test_fullyExitedOperatorRestartsOneToOne() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(avs);
        pool.slash(ops[0], 9000);
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 1000);
        vm.warp(block.timestamp + pool.WITHDRAWAL_DELAY());
        vm.prank(users[0]);
        assertEq(pool.completeWithdrawal(id), 100); // drains assets and shares to 0
        uint256 minted = _deposit(users[1], ops[0], 777);
        assertEq(minted, 777); // clean 1:1 restart, no inherited slash discount
        assertEq(pool.claimOf(users[1], ops[0]), 777);
    }

    function test_redelegateConservesAndNoDoubleCount() public {
        _deposit(users[0], ops[0], 1000);
        _deposit(users[1], ops[1], 500);
        vm.prank(avs);
        pool.slash(ops[1], 2000); // op2 price 0.8
        uint256 claimBefore = pool.claimOf(users[0], ops[0]);
        (uint256 a0,,,,,,) = pool.operators(ops[0]);
        (uint256 a1,,,,,,) = pool.operators(ops[1]);
        vm.prank(users[0]);
        uint256 value = pool.redelegate(ops[0], ops[1], 1000);
        assertEq(value, 1000);
        (uint256 b0,,,,,,) = pool.operators(ops[0]);
        (uint256 b1,,,,,,) = pool.operators(ops[1]);
        assertEq(b0 + b1, a0 + a1); // assets conserved exactly
        assertEq(pool.claimOf(users[0], ops[0]), 0); // no double count
        assertLe(pool.claimOf(users[0], ops[1]), claimBefore);
        assertGe(pool.claimOf(users[0], ops[1]) + 2, claimBefore);
        assertEq(pool.claimOf(users[1], ops[1]), 400); // incumbent undiluted
    }

    function test_deregisterNotInstantEscape() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(ops[0]);
        pool.deregisterAVS();
        vm.warp(block.timestamp + pool.DEREG_DELAY() - 1);
        vm.prank(avs);
        pool.slash(ops[0], 1000); // still slashable inside window
        assertEq(pool.claimOf(users[0], ops[0]), 900);
        vm.warp(block.timestamp + 1); // exactly deregisteredAt + DEREG_DELAY
        vm.prank(avs);
        vm.expectRevert(RestakingPool.NotSlashable.selector);
        pool.slash(ops[0], 1000);
    }

    function test_slashGuards() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(users[0]);
        vm.expectRevert(RestakingPool.NotAVS.selector);
        pool.slash(ops[0], 1000);
        vm.prank(avs);
        vm.expectRevert(RestakingPool.BadBps.selector);
        pool.slash(ops[0], 10_001);
        vm.prank(avs);
        vm.expectRevert(RestakingPool.BadBps.selector);
        pool.slash(ops[0], 0);
        // Never-registered operator is not slashable.
        address rogue = makeAddr("rogue");
        _deposit(users[0], rogue, 1000);
        vm.prank(avs);
        vm.expectRevert(RestakingPool.NotSlashable.selector);
        pool.slash(rogue, 1000);
    }

    function test_completeOnlyOwnerOnce() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 1000);
        vm.warp(block.timestamp + pool.WITHDRAWAL_DELAY());
        vm.prank(users[1]);
        vm.expectRevert(RestakingPool.NotOwner.selector);
        pool.completeWithdrawal(id);
        vm.prank(users[0]);
        pool.completeWithdrawal(id);
        vm.prank(users[0]);
        vm.expectRevert(RestakingPool.AlreadyCompleted.selector);
        pool.completeWithdrawal(id);
    }

    // ---------- fuzz ----------

    function testFuzz_slashScalesClaimsProRata(uint256 a, uint256 b, uint256 bps) public {
        a = bound(a, 1e6, 1e21);
        b = bound(b, 1e6, 1e21);
        bps = bound(bps, 1, 10_000);
        _deposit(users[0], ops[0], a);
        _deposit(users[1], ops[0], b);
        uint256 claimA0 = pool.claimOf(users[0], ops[0]);
        uint256 claimB0 = pool.claimOf(users[1], ops[0]);
        vm.prank(avs);
        pool.slash(ops[0], bps);
        uint256 claimA1 = pool.claimOf(users[0], ops[0]);
        uint256 claimB1 = pool.claimOf(users[1], ops[0]);
        // Each claim scales by (1-bps) up to a few wei of floor dust,
        // and neither grows.
        assertLe(claimA1, claimA0);
        assertLe(claimB1, claimB0);
        assertApproxEqAbs(claimA1, (claimA0 * (10_000 - bps)) / 10_000, 2);
        assertApproxEqAbs(claimB1, (claimB0 * (10_000 - bps)) / 10_000, 2);
    }

    function testFuzz_redelegateNeverCreatesValue(uint256 a, uint256 b, uint256 slashBps, uint256 moveShares) public {
        a = bound(a, 1e6, 1e21);
        b = bound(b, 1e6, 1e21);
        slashBps = bound(slashBps, 0, 9999);
        _deposit(users[0], ops[0], a);
        _deposit(users[1], ops[1], b);
        if (slashBps > 0) {
            vm.prank(avs);
            pool.slash(ops[1], slashBps);
        }
        moveShares = bound(moveShares, 1, a);
        uint256 claimBefore = pool.claimOf(users[0], ops[0]);
        uint256 incumbentBefore = pool.claimOf(users[1], ops[1]);
        vm.prank(users[0]);
        try pool.redelegate(ops[0], ops[1], moveShares) {
            uint256 claimAfter = pool.claimOf(users[0], ops[0]) + pool.claimOf(users[0], ops[1]);
            assertLe(claimAfter, claimBefore);
            assertGe(claimAfter + 3, claimBefore);
            // Incumbent of destination is not diluted beyond dust.
            assertGe(pool.claimOf(users[1], ops[1]) + 1, incumbentBefore);
            assertLe(pool.claimOf(users[1], ops[1]), incumbentBefore);
        } catch {}
    }

    // ---------- V2 A: integer exposure ----------

    function _freshPool() internal returns (MockERC20 t, RestakingPool pl) {
        t = new MockERC20();
        pl = new RestakingPool(t, avs, sink);
        vm.prank(ops[0]);
        pl.registerAVS();
    }

    function _depositTo(MockERC20 t, RestakingPool pl, address user, address op, uint256 amount)
        internal
        returns (uint256)
    {
        t.mint(user, amount);
        vm.startPrank(user);
        t.approve(address(pl), amount);
        uint256 shares = pl.deposit(op, amount);
        vm.stopPrank();
        return shares;
    }

    /// A: continuous exposure is deposit-invariant, integer exposure
    /// is not. A=S=q=2 queued, 6666bps slash, intervening deposit
    /// 2/3/4 -> queued claim drops by exactly 1/2/1 (non-monotone).
    function testV2_integerExposureNonMonotone121() public {
        uint256[3] memory deposits = [uint256(2), 3, 4];
        uint256[3] memory expectedLoss = [uint256(1), 2, 1];
        for (uint256 i = 0; i < 3; i++) {
            (MockERC20 t, RestakingPool pl) = _freshPool();
            _depositTo(t, pl, users[0], ops[0], 2); // A=2,S=2
            vm.prank(users[0]);
            pl.queueWithdrawal(ops[0], 2); // q=2, all queued
            _depositTo(t, pl, users[1], ops[0], deposits[i]);
            uint256 claimBefore = 2; // queued claim pre-slash in all three
            (uint256 aBefore, uint256 sBefore,,,,,) = pl.operators(ops[0]);
            assertEq((2 * aBefore) / sBefore, claimBefore);
            vm.prank(avs);
            pl.slash(ops[0], 6666);
            (uint256 aAfter, uint256 sAfter,,,,,) = pl.operators(ops[0]);
            uint256 claimAfter = (2 * aAfter) / sAfter;
            assertEq(claimBefore - claimAfter, expectedLoss[i]);
        }
    }

    /// A: exposure is carried to completion, not frozen at expiry.
    /// Slash after the delay expires but before complete still hits.
    function testV2_slashAfterExpiryBeforeCompleteStillHits() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 1000);
        vm.warp(block.timestamp + pool.WITHDRAWAL_DELAY() + 1 days); // expired, not completed
        vm.prank(avs);
        pool.slash(ops[0], 5000);
        vm.prank(users[0]);
        assertEq(pool.completeWithdrawal(id), 500);
    }

    // ---------- V2 B: reward injection ----------

    /// B: first deposit 1 + reward 99 -> A=100,S=1, price 100 > 1,
    /// later deposit 99 mints 0 (reverts ZeroShares in this harness;
    /// without the guard it would take the 99 for nothing).
    function testV2_rewardInjectionZeroMint() public {
        _deposit(users[0], ops[0], 1);
        token.mint(users[2], 99);
        vm.startPrank(users[2]);
        token.approve(address(pool), 99);
        pool.injectReward(ops[0], 99);
        vm.stopPrank();
        (uint256 a, uint256 sh,,,,,) = pool.operators(ops[0]);
        assertEq(a, 100);
        assertEq(sh, 1);
        assertGt(a, sh); // price > 1: V1 proof broken at this step
        token.mint(users[1], 99);
        vm.startPrank(users[1]);
        token.approve(address(pool), 99);
        vm.expectRevert(RestakingPool.ZeroShares.selector);
        pool.deposit(ops[0], 99);
        vm.stopPrank();
        // First depositor captures the whole inflated pool.
        assertEq(pool.claimOf(users[0], ops[0]), 100);
    }

    /// B: exact repair bound x >= ceil(m*A/S), enforced by minShares.
    function testV2_minSharesThresholdExact() public {
        _deposit(users[0], ops[0], 1);
        token.mint(users[2], 99);
        vm.startPrank(users[2]);
        token.approve(address(pool), 99);
        pool.injectReward(ops[0], 99); // A=100,S=1
        vm.stopPrank();
        assertEq(pool.minDepositForShares(ops[0], 1), 100);
        assertEq(pool.minDepositForShares(ops[0], 2), 200);
        // x = bound-1 mints m-1 < m: guarded deposit reverts.
        token.mint(users[1], 1000);
        vm.startPrank(users[1]);
        token.approve(address(pool), 1000);
        vm.expectRevert(RestakingPool.BelowMinShares.selector);
        pool.depositWithMinShares(ops[0], 199, 2);
        // x = bound mints exactly m.
        uint256 minted = pool.depositWithMinShares(ops[0], 200, 2);
        vm.stopPrank();
        assertEq(minted, 2);
    }

    /// B: any fixed virtual offset is defeated by unbounded injection.
    function testV2_fixedVirtualOffsetDefeated() public view {
        uint256[4] memory offsets = [uint256(1), 1e3, 1e6, 1e12];
        for (uint256 i = 0; i < 4; i++) {
            uint256 v = offsets[i];
            // Reward injection drives A to 100*(1+v) with S=1: a
            // deposit of 99 mints 0 despite the virtual offset.
            assertEq(pool.virtualMint(99, 100 * (1 + v), 1, v, v), 0);
        }
    }

    function testFuzzV2_minDepositBoundExact(uint256 reward, uint256 m) public {
        reward = bound(reward, 1, 1e18);
        m = bound(m, 1, 1e6);
        (MockERC20 t, RestakingPool pl) = _freshPool();
        _depositTo(t, pl, users[0], ops[0], 1); // S=1
        t.mint(users[2], reward);
        vm.startPrank(users[2]);
        t.approve(address(pl), reward);
        pl.injectReward(ops[0], reward); // A=1+reward
        vm.stopPrank();
        uint256 boundX = pl.minDepositForShares(ops[0], m);
        assertEq(boundX, m * (1 + reward)); // ceil(m*A/1)
        // bound-1 mints < m, bound mints exactly m (pure price math).
        assertLt(((boundX - 1) * 1) / (1 + reward), m);
        assertEq((boundX * 1) / (1 + reward), m);
    }

    // ---------- V2 C: endpoint race ----------

    /// C: while both completion and slash are enabled (t < E and
    /// t >= start+W), transaction order decides the payout.
    function testV2_orderDecidesWhileBothEnabled() public {
        // Slash first: queued payout halved.
        (MockERC20 t1, RestakingPool p1) = _freshPool();
        _depositTo(t1, p1, users[0], ops[0], 1000);
        vm.prank(users[0]);
        uint256 id1 = p1.queueWithdrawal(ops[0], 1000); // t_q = now
        vm.warp(block.timestamp + 1 days);
        vm.prank(ops[0]);
        p1.deregisterAVS(); // t_d = t_q+1d, E = t_q+8d, complete at t_q+7d < E
        vm.warp(block.timestamp + 6 days); // t = t_q+7d: both enabled
        vm.prank(avs);
        p1.slash(ops[0], 5000);
        vm.prank(users[0]);
        assertEq(p1.completeWithdrawal(id1), 500);
        // Complete first: full payout, slash then hits an empty pool.
        (MockERC20 t2, RestakingPool p2) = _freshPool();
        _depositTo(t2, p2, users[0], ops[0], 1000);
        vm.prank(users[0]);
        uint256 id2 = p2.queueWithdrawal(ops[0], 1000);
        vm.warp(block.timestamp + 1 days);
        vm.prank(ops[0]);
        p2.deregisterAVS();
        vm.warp(block.timestamp + 6 days);
        vm.prank(users[0]);
        assertEq(p2.completeWithdrawal(id2), 1000);
        vm.prank(avs);
        assertEq(p2.slash(ops[0], 5000), 0);
    }

    /// C: equality endpoint: t_d == t_q and W == D, so completion time
    /// equals E exactly. Slash is already dead (t < E exclusive),
    /// completion succeeds (inclusive): no race, order irrelevant.
    function testV2_equalityEndpointNoRace() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 1000); // t_q
        vm.prank(ops[0]);
        pool.deregisterAVS(); // t_d = t_q, E = t_q+7d = complete time
        vm.warp(block.timestamp + pool.WITHDRAWAL_DELAY()); // t = E
        vm.prank(avs);
        vm.expectRevert(RestakingPool.NotSlashable.selector);
        pool.slash(ops[0], 5000);
        vm.prank(users[0]);
        assertEq(pool.completeWithdrawal(id), 1000);
    }

    /// C: deregister first, queue later: E passes before completion,
    /// but a slash inside the window still hits the queued shares.
    function testV2_deregisterFirstWindowSlashHitsQueued() public {
        _deposit(users[0], ops[0], 1000);
        vm.prank(ops[0]);
        pool.deregisterAVS(); // t_d, E = t_d+7d
        vm.warp(block.timestamp + 1 days);
        vm.prank(users[0]);
        uint256 id = pool.queueWithdrawal(ops[0], 1000); // t_q = t_d+1d
        vm.warp(block.timestamp + 5 days); // t_d+6d < E, still slashable
        vm.prank(avs);
        pool.slash(ops[0], 5000);
        vm.warp(block.timestamp + 2 days); // past E and past complete time
        vm.prank(users[0]);
        assertEq(pool.completeWithdrawal(id), 500);
    }

    /// C: early-exit condition arithmetic: completing strictly before
    /// the slash window closes (t_q+W < t_d+D) iff W-D < t_d-t_q.
    function testFuzzV2_earlyExitCondition(int256 dtDays, uint256 wDays, uint256 dDays) public pure {
        dtDays = bound(dtDays, -30, 30);
        wDays = bound(wDays, 1, 30);
        dDays = bound(dDays, 1, 30);
        int256 completeAt = int256(wDays); // t_q = 0
        int256 windowEnd = dtDays + int256(dDays); // E = t_d + D
        bool completesBeforeClose = completeAt < windowEnd;
        bool condition = int256(wDays) - int256(dDays) < dtDays;
        assertEq(completesBeforeClose, condition);
    }

    // ---------- V2 D: allocation accounting ----------

    /// D: dA = A*alpha*w/H^2. A=10000, H=5000, w=1000, alpha=2500
    /// -> dA=1000. Whole-pool bps would take 2500 (overstates);
    /// naive alpha*w/H share would take 500 (understates by 1/H).
    function testV2_allocationDeltaFormula() public {
        _deposit(users[0], ops[0], 10_000);
        vm.prank(ops[0]);
        pool.setAllocation(1000, 5000);
        assertEq(pool.allocationSlashDelta(ops[0], 2500), 1000);
        vm.prank(avs);
        uint256 amount = pool.slashAllocated(ops[0], 2500);
        assertEq(amount, 1000);
        assertEq(pool.claimOf(users[0], ops[0]), 9000);
        assertEq(token.balanceOf(sink), 1000);
    }

    function testV2_allocationGuards() public {
        _deposit(users[0], ops[0], 10_000);
        vm.prank(ops[0]);
        vm.expectRevert(RestakingPool.BadAllocation.selector);
        pool.setAllocation(6000, 5000); // w > H
        vm.prank(ops[0]);
        pool.setAllocation(1000, 5000);
        vm.expectRevert(RestakingPool.BadAllocation.selector);
        pool.allocationSlashDelta(ops[0], 5001); // alpha > H
        // Full allocation w=H=10000, alpha=10000 -> whole pool.
        vm.prank(ops[0]);
        pool.setAllocation(10_000, 10_000);
        assertEq(pool.allocationSlashDelta(ops[0], 10_000), 10_000);
    }

    function testFuzzV2_allocationDeltaExactAndBounded(uint256 a, uint256 h, uint256 w, uint256 alpha) public {
        a = bound(a, 1e6, 1e21);
        h = bound(h, 1, 10_000);
        w = bound(w, 0, h);
        alpha = bound(alpha, 0, h);
        (MockERC20 t, RestakingPool pl) = _freshPool();
        _depositTo(t, pl, users[0], ops[0], a);
        vm.prank(ops[0]);
        pl.setAllocation(w, h);
        uint256 delta = pl.allocationSlashDelta(ops[0], alpha);
        assertEq(delta, (a * alpha * w) / (h * h)); // exact formula
        assertLe(delta, a); // never exceeds pool
        assertLe(delta, (a * w) / h + 1); // <= A*w/H up to dust
        // Monotone in w: doubling allocation never shrinks delta.
        if (w * 2 <= h) {
            vm.prank(ops[0]);
            pl.setAllocation(w * 2, h);
            assertGe(pl.allocationSlashDelta(ops[0], alpha), delta);
        }
    }
}
