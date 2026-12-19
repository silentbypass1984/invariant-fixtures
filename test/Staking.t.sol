// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @title StakingInvariantV2 — rewardPerToken accumulator (Synthetix/MasterChef style)
/// @notice Single-file fixture: MockERC20 x2 + minimal staking (stake /
/// withdraw / claim, rewardRate, rewardPerToken accumulator at 1e18 scale,
/// lastUpdateTime, periodFinish, notifyRewardAmount with mid-period rollover)
/// injected in the same file. No external imports beyond forge-std.
/// @dev Quantifier discipline: conservation is arbitrary-sequence (ghost
/// segment accounting), monotonicity is per-action checkpointed, empty-period
/// stranding and phantom-notify insolvency are exact unit characterizations.
/// @dev Key findings pinned by tests:
/// 1. Empty-pool intervals strand rewards permanently: updateReward advances
///    lastUpdateTime even when totalStaked == 0, so rate*emptyDt is never
///    allocated to anyone (exact amount, recoverable only by re-notify).
/// 2. notifyRewardAmount trusts that `amount` was actually transferred:
///    the balance check `rate <= balance/duration` counts unclaimed rewards,
///    so a phantom notify (no transfer) passes and creates obligations
///    exceeding the contract balance — last claimer cannot be paid.
/// 3. Accumulator dust is tightly bounded per segment (V2, verified):
///    0 <= D <= sum_j min(R_j, ceil(S_j/1e18) + n_j - 1), over every
///    non-empty segment j including the pending virtual settlement segment;
///    R_j = released in segment, S_j = totalStaked, n_j = holders.
///    Equality is attained (two users holding 1e18-1 each, release 3, dust 3).
/// 4. Monotonicity: claimed+earned per user is non-decreasing; earned ALONE
///    is NOT monotonic — claim() moves earned into claimed, earned drops
///    (to zero) while the sum is unchanged. Assert only the sum.
/// 5. Cross-period notify resets the time baseline (lastUpdateTime = now);
///    stranded rewards are already inside cumulative injected K and must
///    never be added to obligations a second time: total obligation <= K.

contract MockERC20 {
    string public name;
    uint8 public decimals = 18;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(string memory name_) {
        name = name_;
    }

    function mint(address to, uint256 amount) external {
        totalSupply += amount;
        balanceOf[to] += amount;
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

/// @notice Minimal Synthetix-style StakingRewards. Semantics copied faithfully:
/// rewardPerTokenStored / userRewardPerTokenPaid / rewards crystallization,
/// lastUpdateTime = min(now, periodFinish) on every update (even empty pool),
/// notify rollover remaining = (periodFinish-now)*rate, balance sanity check.
contract MiniStaking {
    MockERC20 public stakingToken;
    MockERC20 public rewardsToken;
    address public owner;

    uint256 public rewardRate;
    uint256 public rewardsDuration;
    uint256 public periodFinish;
    uint256 public lastUpdateTime;
    uint256 public rewardPerTokenStored;

    mapping(address => uint256) public userRewardPerTokenPaid;
    mapping(address => uint256) public rewards;
    mapping(address => uint256) public balances;
    uint256 public totalStaked;

    constructor(MockERC20 stakingToken_, MockERC20 rewardsToken_, uint256 duration_) {
        stakingToken = stakingToken_;
        rewardsToken = rewardsToken_;
        rewardsDuration = duration_;
        owner = msg.sender;
    }

    function rewardPerToken() public view returns (uint256) {
        if (totalStaked == 0) return rewardPerTokenStored;
        uint256 end = block.timestamp < periodFinish ? block.timestamp : periodFinish;
        if (end <= lastUpdateTime) return rewardPerTokenStored;
        return rewardPerTokenStored + ((end - lastUpdateTime) * rewardRate * 1e18) / totalStaked;
    }

    function earned(address account) public view returns (uint256) {
        return (balances[account] * (rewardPerToken() - userRewardPerTokenPaid[account])) / 1e18 + rewards[account];
    }

    modifier updateReward(address account) {
        rewardPerTokenStored = rewardPerToken();
        lastUpdateTime = block.timestamp < periodFinish ? block.timestamp : periodFinish;
        if (account != address(0)) {
            rewards[account] = earned(account);
            userRewardPerTokenPaid[account] = rewardPerTokenStored;
        }
        _;
    }

    function stake(uint256 amount) external updateReward(msg.sender) {
        require(amount > 0, "zero stake");
        totalStaked += amount;
        balances[msg.sender] += amount;
        stakingToken.transferFrom(msg.sender, address(this), amount);
    }

    function withdraw(uint256 amount) external updateReward(msg.sender) {
        require(amount > 0 && amount <= balances[msg.sender], "bad withdraw");
        totalStaked -= amount;
        balances[msg.sender] -= amount;
        stakingToken.transfer(msg.sender, amount);
    }

    function getReward() external updateReward(msg.sender) {
        uint256 reward = rewards[msg.sender];
        if (reward > 0) {
            rewards[msg.sender] = 0;
            rewardsToken.transfer(msg.sender, reward);
        }
    }

    function notifyRewardAmount(uint256 amount) external updateReward(address(0)) {
        require(msg.sender == owner, "not owner");
        if (block.timestamp >= periodFinish) {
            rewardRate = amount / rewardsDuration;
        } else {
            uint256 remaining = (periodFinish - block.timestamp) * rewardRate;
            rewardRate = (amount + remaining) / rewardsDuration;
        }
        require(rewardRate <= rewardsToken.balanceOf(address(this)) / rewardsDuration, "rate too high");
        lastUpdateTime = block.timestamp;
        periodFinish = block.timestamp + rewardsDuration;
    }

    function setRewardsDuration(uint256 duration_) external {
        require(msg.sender == owner, "not owner");
        require(block.timestamp >= periodFinish, "period active");
        rewardsDuration = duration_;
    }
}

contract StakingHandler is Test {
    MiniStaking public staking;
    MockERC20 public stakingToken;
    MockERC20 public rewardsToken;
    address[4] public actors;

    // Ghost segment accounting. Segments are cut at every action; between
    // actions only time moves, so rate/totalStaked/periodFinish are constant
    // per segment and ghost integrals are exact.
    uint256 public gClock; // integral of rate over elapsed period time
    uint256 public gAlloc; // part of gClock while totalStaked > 0
    uint256 public gStranded; // part of gClock while totalStaked == 0
    uint256 public gTrunc; // sum of (amount+remaining) - rate*duration at notify
    uint256 public gInjected; // K: rewards actually transferred in (real funding)
    uint256 public gClaimed;
    uint256 public gActions; // updateReward-triggering actions (statistic)
    uint256 public gDustBound; // sum of closed-segment dust bound terms

    // Open segment snapshot. A segment runs between updateReward-triggering
    // actions; warp alone does not cut it (the contract floors the whole
    // interval in one rewardPerToken division, so ghost must too).
    uint256 public segStart;
    uint256 public segRate;
    uint256 public segFinish;
    uint256 public segS; // totalStaked during segment
    uint256 public segN; // holders (balance > 0) during segment

    uint256 public prevRpt;
    uint256[4] public prevUserTotal; // claimed[i] + earned(actor[i]) checkpoint
    uint256[4] public claimedOf;

    /// @dev Two-step wiring: handler deploys MiniStaking (so handler is its
    /// owner for notify), then init() binds addresses and funds actors.
    function deployStaking(MockERC20 s, MockERC20 r) external returns (MiniStaking) {
        return new MiniStaking(s, r, 1000);
    }

    function init(MiniStaking staking_, MockERC20 s, MockERC20 r) external {
        staking = staking_;
        stakingToken = s;
        rewardsToken = r;
        for (uint256 i = 0; i < 4; i++) {
            actors[i] = address(uint160(0xA000 + i));
            s.mint(actors[i], 1e30);
            vm.prank(actors[i]);
            s.approve(address(staking_), type(uint256).max);
        }
        _openSegment();
    }

    function _holders() internal view returns (uint256 n) {
        for (uint256 i = 0; i < 4; i++) {
            if (staking.balances(actors[i]) > 0) n++;
        }
    }

    function _openSegment() internal {
        segStart = block.timestamp;
        segRate = staking.rewardRate();
        segFinish = staking.periodFinish();
        segS = staking.totalStaked();
        segN = _holders();
    }

    /// @notice Released amount of the open segment up to now (capped at
    /// periodFinish; time past finish releases nothing).
    function _segReleased() internal view returns (uint256) {
        uint256 end = block.timestamp < segFinish ? block.timestamp : segFinish;
        if (end <= segStart) return 0;
        return segRate * (end - segStart);
    }

    /// @notice Tight per-segment dust term: min(R, ceil(S/1e18) + n - 1).
    /// Accumulator floor loses < S/1e18, each holder's earned floor < 1,
    /// total integer dust of the segment <= ceil(S/1e18) + n - 1, and never
    /// more than the amount released. Empty segments allocate nothing and
    /// contribute no dust (their release is stranded, not dust).
    function _segDustTerm(uint256 released) internal view returns (uint256) {
        if (segS == 0) return 0;
        uint256 term = (segS + 1e18 - 1) / 1e18 + segN - 1;
        return released < term ? released : term;
    }

    function _closeSegment() internal {
        uint256 released = _segReleased();
        gClock += released;
        if (segS > 0) {
            gAlloc += released;
            gDustBound += _segDustTerm(released);
        } else {
            gStranded += released;
        }
    }

    /// @notice Ghost state including the pending virtual settlement segment
    /// up to now (view): its release and dust term count exactly as if an
    /// updateReward action settled it at this timestamp.
    function ghostView()
        external
        view
        returns (
            uint256 alloc,
            uint256 stranded,
            uint256 clock,
            uint256 trunc,
            uint256 injected,
            uint256 claimed,
            uint256 unreleased,
            uint256 dustBound
        )
    {
        uint256 released = _segReleased();
        alloc = gAlloc;
        stranded = gStranded;
        clock = gClock + released;
        if (segS > 0) alloc += released;
        else stranded += released;
        trunc = gTrunc;
        injected = gInjected;
        claimed = gClaimed;
        uint256 finish = staking.periodFinish();
        unreleased = block.timestamp < finish ? staking.rewardRate() * (finish - block.timestamp) : 0;
        dustBound = gDustBound + _segDustTerm(released);
    }

    /// @dev Only claimed+earned is asserted non-decreasing. earned alone is
    /// NOT monotonic: claim() crystallizes then pays out, earned drops to
    /// zero while claimed rises by the same amount (see unit test
    /// test_earnedAloneDecreasesOnClaimTotalMonotonic).
    function _assertMonotonic() internal view {
        assertGe(staking.rewardPerToken(), prevRpt, "rewardPerToken decreased");
        for (uint256 i = 0; i < 4; i++) {
            assertGe(claimedOf[i] + staking.earned(actors[i]), prevUserTotal[i], "user total decreased");
        }
    }

    function _checkpoint() internal {
        _assertMonotonic();
        prevRpt = staking.rewardPerToken();
        for (uint256 i = 0; i < 4; i++) {
            prevUserTotal[i] = claimedOf[i] + staking.earned(actors[i]);
        }
    }

    function stake(uint256 actorSeed, uint256 amount) external {
        _closeSegment();
        _assertMonotonic();
        address actor = actors[bound(actorSeed, 0, 3)];
        amount = bound(amount, 1, 1e21);
        vm.prank(actor);
        staking.stake(amount);
        gActions++;
        _openSegment();
        _checkpoint();
    }

    function withdraw(uint256 actorSeed, uint256 amount) external {
        uint256 idx = bound(actorSeed, 0, 3);
        uint256 bal = staking.balances(actors[idx]);
        if (bal == 0) return; // no updateReward happens; segment stays open
        _closeSegment();
        _assertMonotonic();
        amount = bound(amount, 1, bal);
        vm.prank(actors[idx]);
        staking.withdraw(amount);
        gActions++;
        _openSegment();
        _checkpoint();
    }

    function claim(uint256 actorSeed) external {
        _closeSegment();
        _assertMonotonic();
        uint256 idx = bound(actorSeed, 0, 3);
        uint256 due = staking.earned(actors[idx]);
        uint256 before = rewardsToken.balanceOf(actors[idx]);
        vm.prank(actors[idx]);
        staking.getReward();
        assertEq(rewardsToken.balanceOf(actors[idx]) - before, due, "claim paid != earned");
        claimedOf[idx] += due;
        gClaimed += due;
        gActions++;
        _openSegment();
        _checkpoint();
    }

    function warp(uint256 dt) external {
        // Warp does not cut the segment: no updateReward runs, the pending
        // virtual settlement segment just grows.
        _assertMonotonic();
        vm.warp(block.timestamp + bound(dt, 0, 3000));
        _checkpoint();
    }

    function notify(uint256 amount) external {
        _closeSegment();
        _assertMonotonic();
        amount = bound(amount, 1, 1e21);
        uint256 finish = staking.periodFinish();
        bool crossPeriod = block.timestamp >= finish;
        uint256 remaining = block.timestamp < finish ? (finish - block.timestamp) * staking.rewardRate() : 0;
        // Funded notify only: transfer first, then notify (phantom notify is
        // characterized separately in unit tests).
        rewardsToken.mint(address(this), amount);
        rewardsToken.transfer(address(staking), amount);
        gInjected += amount;
        staking.notifyRewardAmount(amount);
        gTrunc += (amount + remaining) - staking.rewardRate() * staking.rewardsDuration();
        // Time baseline: notify always re-bases lastUpdateTime to now. In
        // particular cross-period notify must not resurrect the old
        // period's clock (stranded time stays stranded, never re-released).
        assertEq(staking.lastUpdateTime(), block.timestamp, "notify baseline != now");
        assertEq(staking.periodFinish(), block.timestamp + staking.rewardsDuration(), "periodFinish != now+duration");
        if (crossPeriod) {
            assertEq(remaining, 0, "cross-period remaining must be zero");
        }
        gActions++;
        _openSegment();
        _checkpoint();
    }
}

contract StakingInvariantTest is StdInvariant, Test {
    MockERC20 internal stakingToken;
    MockERC20 internal rewardsToken;
    MiniStaking internal staking;
    StakingHandler internal handler;

    function setUp() public {
        vm.warp(1_000_000);
        stakingToken = new MockERC20("STK");
        rewardsToken = new MockERC20("RWD");
        handler = new StakingHandler();
        staking = handler.deployStaking(stakingToken, rewardsToken);
        handler.init(staking, stakingToken, rewardsToken);
        targetContract(address(handler));
        bytes4[] memory selectors = new bytes4[](5);
        selectors[0] = StakingHandler.stake.selector;
        selectors[1] = StakingHandler.withdraw.selector;
        selectors[2] = StakingHandler.claim.selector;
        selectors[3] = StakingHandler.warp.selector;
        selectors[4] = StakingHandler.notify.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
    }

    function _sumEarned() internal view returns (uint256 sum) {
        for (uint256 i = 0; i < 4; i++) {
            sum += staking.earned(handler.actors(i));
        }
    }

    /// @notice Arbitrary-sequence conservation:
    /// injected == claimed + earned + dust + stranded + unreleased + trunc,
    /// with tight dust bound 0 <= dust <= sum_j min(R_j, ceil(S_j/1e18)+n_j-1)
    /// over all non-empty segments incl. the pending virtual settlement one.
    function invariant_conservation() public view {
        (
            uint256 alloc,
            uint256 stranded,
            uint256 clock,
            uint256 trunc,
            uint256 injected,
            uint256 claimed,
            uint256 unreleased,
            uint256 dustBound
        ) = handler.ghostView();
        assertEq(clock, alloc + stranded, "clock != alloc + stranded");
        assertEq(injected, clock + unreleased + trunc, "injected != clock+unreleased+trunc");
        uint256 earnedSum = _sumEarned();
        assertLe(claimed + earnedSum, alloc, "claimed+earned exceeds allocated");
        uint256 dust = alloc - claimed - earnedSum;
        assertLe(dust, dustBound, "accumulator dust above tight segment bound");
    }

    /// @notice Total obligation never exceeds cumulative real funding K.
    /// Stranded rewards are already inside K: counting them again as fresh
    /// obligation (e.g. after cross-period notify) would double-count.
    /// Handler notify is always funded; phantom notify breaks the real-
    /// funding premise and is characterized separately in unit tests.
    function invariant_obligationLeInjected() public view {
        (, uint256 stranded,, uint256 trunc, uint256 injected, uint256 claimed, uint256 unreleased,) =
            handler.ghostView();
        uint256 earnedSum = _sumEarned();
        assertLe(claimed + earnedSum + unreleased, injected, "obligation exceeds injected K");
        assertLe(
            claimed + earnedSum + stranded + unreleased + trunc,
            injected,
            "obligation+stranded+trunc exceeds injected K (double count?)"
        );
    }

    function invariant_balances() public view {
        (,,,, uint256 injected, uint256 claimed,,) = handler.ghostView();
        assertEq(rewardsToken.balanceOf(address(staking)), injected - claimed, "rewards balance");
        assertEq(stakingToken.balanceOf(address(staking)), staking.totalStaked(), "staking balance");
        uint256 balSum;
        for (uint256 i = 0; i < 4; i++) {
            balSum += staking.balances(handler.actors(i));
        }
        assertEq(balSum, staking.totalStaked(), "balances sum != totalStaked");
    }

    /// @notice claimed+earned monotonic vs checkpoint. earned alone is NOT
    /// asserted: claim() reduces earned (pays it into claimed).
    function invariant_claimedPlusEarnedMonotonic() public view {
        assertGe(staking.rewardPerToken(), handler.prevRpt(), "rpt below checkpoint");
        for (uint256 i = 0; i < 4; i++) {
            assertGe(
                handler.claimedOf(i) + staking.earned(handler.actors(i)),
                handler.prevUserTotal(i),
                "user total below checkpoint"
            );
        }
    }
}

contract StakingUnitTest is Test {
    MockERC20 internal stk;
    MockERC20 internal rwd;
    MiniStaking internal staking;
    address internal alice = address(0xA11CE);
    address internal bob = address(0xB0B);
    address internal carol = address(0xCA401);

    function setUp() public {
        vm.warp(1_000_000);
        stk = new MockERC20("STK");
        rwd = new MockERC20("RWD");
        staking = new MiniStaking(stk, rwd, 100);
        address[3] memory users = [alice, bob, carol];
        for (uint256 i = 0; i < 3; i++) {
            stk.mint(users[i], 1e24);
            vm.prank(users[i]);
            stk.approve(address(staking), type(uint256).max);
        }
    }

    function _fundNotify(uint256 amount) internal {
        rwd.mint(address(this), amount);
        rwd.transfer(address(staking), amount);
        staking.notifyRewardAmount(amount);
    }

    function test_basicEarnClaimExact() public {
        _fundNotify(10_000); // rate 100/s, duration 100
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 50);
        assertEq(staking.earned(alice), 5_000);
        vm.prank(alice);
        staking.getReward();
        assertEq(rwd.balanceOf(alice), 5_000);
        assertEq(staking.earned(alice), 0);
    }

    function test_emptyPeriodStrandsExact() public {
        _fundNotify(10_000); // rate 100
        vm.warp(block.timestamp + 40); // empty pool 40s -> 4000 stranded
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 60); // period ends
        assertEq(staking.earned(alice), 6_000, "late staker must not capture stranded");
        vm.prank(alice);
        staking.getReward();
        assertEq(rwd.balanceOf(address(staking)), 4_000, "stranded stays in contract");
        // Stranded is recoverable only by re-notify against the balance:
        staking.notifyRewardAmount(4_000); // no transfer; balance check passes
        assertEq(staking.rewardRate(), 40);
        vm.warp(block.timestamp + 100);
        assertEq(staking.earned(alice), 4_000, "recycled stranded pays out");
    }

    function test_phantomNotifyInsolvency() public {
        _fundNotify(10_000);
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 100);
        assertEq(staking.earned(alice), 10_000);
        // Phantom notify: no transfer. Balance check counts unclaimed 10000.
        staking.notifyRewardAmount(10_000);
        assertEq(staking.rewardRate(), 100);
        vm.warp(block.timestamp + 100);
        assertEq(staking.earned(alice), 20_000, "obligations exceed balance");
        assertEq(rwd.balanceOf(address(staking)), 10_000);
        vm.prank(alice);
        vm.expectRevert(); // transfer underflows: last claimer cannot be paid
        staking.getReward();
    }

    function test_flashStakeSameBlockZero() public {
        _fundNotify(10_000);
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 50);
        // Bob flash-stakes and exits in the same block/timestamp.
        vm.startPrank(bob);
        staking.stake(1e18);
        assertEq(staking.earned(bob), 0, "flash stake earns zero");
        staking.withdraw(1e18);
        staking.getReward();
        vm.stopPrank();
        assertEq(rwd.balanceOf(bob), 0);
        assertEq(staking.earned(alice), 5_000, "alice unaffected");
    }

    function test_stakeAfterPeriodFinishZeroThenNotify() public {
        _fundNotify(10_000);
        vm.warp(block.timestamp + 150); // period over, pool was empty
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 1000);
        assertEq(staking.earned(alice), 0, "no rewards after finish");
        _fundNotify(5_000); // rate 50
        vm.warp(block.timestamp + 100);
        assertEq(staking.earned(alice), 5_000);
    }

    function test_notifyMidPeriodRolloverExact() public {
        _fundNotify(10_000); // rate 100
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 30);
        assertEq(staking.earned(alice), 3_000);
        _fundNotify(7_000); // remaining 7000 rolled: rate=(7000+7000)/100=140
        assertEq(staking.rewardRate(), 140);
        vm.warp(block.timestamp + 100);
        assertEq(staking.earned(alice), 17_000, "rollover conserves total injected");
        vm.prank(alice);
        staking.getReward();
        assertEq(rwd.balanceOf(address(staking)), 0);
    }

    function test_rateDownEarnedMonotonic() public {
        _fundNotify(100_000); // rate 1000
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 10);
        uint256 e1 = staking.earned(alice);
        assertEq(e1, 10_000);
        _fundNotify(100); // remaining 90_000 rolled, rate drops to 901
        assertEq(staking.rewardRate(), 901);
        assertGe(staking.earned(alice), e1, "rate down must not cut accrued");
        vm.warp(block.timestamp + 10);
        assertEq(staking.earned(alice), e1 + 9_010);
    }

    function test_multiUserTimingProRata() public {
        _fundNotify(10_000); // rate 100
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 50); // alice alone: 5000
        vm.prank(bob);
        staking.stake(300);
        vm.warp(block.timestamp + 50); // split 1:3 of 5000
        assertEq(staking.earned(alice), 6_250);
        assertEq(staking.earned(bob), 3_750);
    }

    function test_lastClaimDustBounded() public {
        _fundNotify(10_001); // rate 100, trunc 1
        vm.prank(alice);
        staking.stake(3);
        vm.prank(bob);
        staking.stake(7);
        vm.prank(carol);
        staking.stake(11);
        vm.warp(block.timestamp + 100);
        address[3] memory users = [alice, bob, carol];
        uint256 paid;
        for (uint256 i = 0; i < 3; i++) {
            uint256 due = staking.earned(users[i]);
            vm.prank(users[i]);
            staking.getReward();
            paid += due;
        }
        uint256 residual = rwd.balanceOf(address(staking));
        assertEq(paid + residual, 10_001, "conservation exact");
        // residual = trunc(1) + accumulator/user dust, small vs stakes/1e18=0
        assertLe(residual, 1 + 3 + 3, "dust above trunc+users bound");
    }

    function test_withdrawRestakeNoDoubleCount() public {
        _fundNotify(10_000);
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 50);
        vm.prank(alice);
        staking.withdraw(100);
        assertEq(staking.earned(alice), 5_000);
        vm.warp(block.timestamp + 50); // empty: 5000 stranded
        vm.prank(alice);
        staking.stake(100);
        assertEq(staking.earned(alice), 5_000, "no double count, no stranded capture");
    }

    /// @notice Dust bound equality: two users each hold 1e18-1 (S=2e18-2,
    /// n=2), release R=3. Bound term min(3, ceil(S/1e18)+2-1)=min(3,3)=3.
    /// Accumulator increment floor(3*1e18/S)=1, each earned
    /// floor((1e18-1)*1/1e18)=0, so dust = 3 - 0 = 3 exactly.
    function test_dustBoundEqualityTwoUsers() public {
        _fundNotify(300); // rate 3/s, duration 100
        vm.prank(alice);
        staking.stake(1e18 - 1);
        vm.prank(bob);
        staking.stake(1e18 - 1);
        vm.warp(block.timestamp + 1); // R = 3 released
        assertEq(staking.totalStaked(), 2e18 - 2);
        assertEq(staking.earned(alice), 0);
        assertEq(staking.earned(bob), 0);
        uint256 released = 3;
        uint256 bound_ = released < 3 ? released : 3; // min(R, ceil(S/Q)+n-1)
        uint256 dust = released - staking.earned(alice) - staking.earned(bob);
        assertEq(dust, 3, "dust must attain bound");
        assertEq(dust, bound_, "dust != tight bound");
        // Settle both: still zero paid, 3 wei dust + 297 unreleased remain.
        vm.prank(alice);
        staking.getReward();
        vm.prank(bob);
        staking.getReward();
        assertEq(rwd.balanceOf(alice) + rwd.balanceOf(bob), 0);
        assertEq(rwd.balanceOf(address(staking)), 300);
    }

    /// @notice earned alone is not monotonic: claim reduces earned to zero;
    /// claimed+earned is unchanged by the claim and non-decreasing after.
    function test_earnedAloneDecreasesOnClaimTotalMonotonic() public {
        _fundNotify(10_000); // rate 100
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 50);
        uint256 earnedBefore = staking.earned(alice);
        assertEq(earnedBefore, 5_000);
        vm.prank(alice);
        staking.getReward();
        uint256 earnedAfter = staking.earned(alice);
        assertEq(earnedAfter, 0, "claim must reduce earned");
        assertLt(earnedAfter, earnedBefore, "earned alone decreased");
        uint256 claimed = rwd.balanceOf(alice);
        assertEq(claimed + earnedAfter, earnedBefore, "claimed+earned unchanged by claim");
        vm.warp(block.timestamp + 50);
        assertGe(claimed + staking.earned(alice), earnedBefore, "claimed+earned non-decreasing");
        assertEq(claimed + staking.earned(alice), 10_000);
    }

    /// @notice Cross-period notify: baseline resets to now, stranded from the
    /// empty interval is not re-released or double-counted; total
    /// obligation stays <= cumulative real funding K.
    function test_crossPeriodNotifyBaselineNoDoubleCount() public {
        _fundNotify(10_000); // K=10000, rate 100, duration 100
        vm.warp(block.timestamp + 40); // empty pool: 4000 stranded
        vm.prank(alice);
        staking.stake(100);
        vm.warp(block.timestamp + 60); // period ends
        assertEq(staking.earned(alice), 6_000);
        vm.warp(block.timestamp + 500); // long past periodFinish
        uint256 t0 = block.timestamp;
        _fundNotify(5_000); // K=15000, cross-period, rate 50
        assertEq(staking.lastUpdateTime(), t0, "baseline must reset to now");
        assertEq(staking.periodFinish(), t0 + 100);
        assertEq(staking.rewardRate(), 50);
        assertEq(staking.earned(alice), 6_000, "stranded not re-allocated at notify");
        vm.warp(block.timestamp + 100);
        // Only the new 5000 accrues; the stranded 4000 is not paid twice.
        assertEq(staking.earned(alice), 11_000);
        uint256 obligation = staking.earned(alice); // claimed 0, unreleased 0
        assertLe(obligation, 15_000, "obligation exceeds K");
        vm.prank(alice);
        staking.getReward();
        assertEq(rwd.balanceOf(alice), 11_000);
        assertEq(rwd.balanceOf(address(staking)), 4_000, "stranded remains, counted once in K");
    }

    function testFuzz_singleUserNeverExceedsInjected(uint256 stakeAmt, uint256 notifyAmt, uint256 dt) public {
        stakeAmt = bound(stakeAmt, 1, 1e24);
        notifyAmt = bound(notifyAmt, 100, 1e24);
        dt = bound(dt, 0, 10_000);
        _fundNotify(notifyAmt);
        vm.prank(alice);
        staking.stake(stakeAmt);
        vm.warp(block.timestamp + dt);
        assertLe(staking.earned(alice), notifyAmt, "earned exceeds injected");
    }
}
