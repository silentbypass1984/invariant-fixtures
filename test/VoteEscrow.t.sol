// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @notice Vote-escrow (ve) invariant harness, V2 (post-review).
/// @dev V1 file unchanged. V2 answers the three finding items with
///      sequences, not prose:
///
///      A. 255-step checkpoint truncation. The finding claimed an empty
///         256-week jump plus a fresh 2-week lock breaks
///         totalSupply == sum(balanceOf) (253sW != 2sW). Measured on
///         the V1 parameters that equality SURVIVES: MAXTIME = 208
///         weeks < 255 steps, so bias and slope have already decayed
///         to exactly zero before the walk truncates, and every
///         scheduled slopeChange sits within 208 weeks of the last
///         checkpoint. What truncation DOES break is the timestamp:
///         the walk ends 1 week short of now, yet globalPoint.ts is
///         stamped `now` — the stored point lies about its age
///         (checkpointLag == 1 week, pinned below). The equality
///         breaks exactly when MAXTIME exceeds the step cap: with
///         MAXTIME = 300 weeks, a 256-week lock, a 256-week empty
///         jump and a fresh 2-week lock give totalSupply = 3sW
///         against a true sum of 2sW; the excess is precisely
///         residualSlope * checkpointLag. The fix (loopCap = 0,
///         walk until t == now and require it) reconciles exactly
///         on the same sequence. Assertion to carry into production:
///         after every checkpoint, lastWalkEnd == block.timestamp;
///         never trust a point whose ts was stamped past its walk.
///
///      B. Split-lock loss bound. Same end, amount A split into n
///         accounts: total slope = sum floor(ai / MAXTIME), single
///         slope = floor(A / MAXTIME). Loss is NOT strict (exact
///         multiples lose zero) and never negative (splitting cannot
///         amplify): 0 <= single - split = deltaSlope * D where
///         deltaSlope <= n - 1 and D = seconds remaining. Dust
///         splitting is the extreme: pieces below MAXTIME wei have
///         slope 0 and the whole power vanishes. Against the ideal
///         A*D/MAXTIME the single lock itself loses exactly
///         (A mod MAXTIME) * D / MAXTIME < D, plus slope * (week
///         rounding) < slope * 1 week when the requested unlock is
///         rounded down.
///
///      C. Historical interpolation. balanceOfAt from per-user point
///         history is EXACT between actions (slope is constant
///         there), including queries before a later increase/extend;
///         a query at the exact action timestamp returns the
///         post-action point. Naive global interpolation
///         (bias - slope * dt, ignoring scheduled slopeChanges) is
///         NOT exact: after locks expire inside the interval it
///         under-decays the slope drop and underestimates by exactly
///         sum over expired locks of slope_i * (t - end_i). Walking
///         slopeChanges from the historical point (Curve supply_at
///         style) is exact. Extend only-increases is a SAME-INSTANT
///         quantifier: cross-time, post-extend power can sit below
///         the historical peak. Real Curve MAXTIME is 4*365 days,
///         not 208 weeks; the 1460-day variant is pinned too.
///
///      Honest boundaries: simplified model, int256 points, mock
///      token (no fee-on-transfer — finding D: that breaks principal
///      conservation first), no delegation/boost (breaks per-user
///      power <= principal), no smart-wallet checker. History here
///      is append-only arrays with linear scan, not Curve's epoch
///      binary search; magnitudes are test-bounded.

contract MockERC20V2 {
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

contract VoteEscrowV2 {
    uint256 public constant WEEK = 1 weeks;
    uint256 public immutable MAXTIME;
    /// @notice Weekly walk cap. 255 = legacy Curve-style truncation.
    ///         0 = fixed: walk until t == now, require completeness.
    uint256 public immutable loopCap;

    MockERC20V2 public immutable token;

    struct Locked {
        uint256 amount;
        uint256 end;
    }

    struct Point {
        int256 bias;
        int256 slope;
        uint256 ts;
    }

    mapping(address => Locked) public locked;
    mapping(address => Point) public userPoint;
    mapping(uint256 => int256) public slopeChanges;
    Point public globalPoint;

    /// @notice Where the last checkpoint walk actually stopped, and
    ///         how far short of `now` that was. Legacy truncation
    ///         stamps globalPoint.ts = now regardless; lag exposes it.
    uint256 public lastWalkEnd;
    uint256 public checkpointLag;

    mapping(address => Point[]) public userHistory;
    Point[] public globalHistory;

    error ZeroAmount();
    error ExistingLock();
    error NoLock();
    error LockExpired();
    error UnlockTooSoon();
    error UnlockTooFar();
    error NotExpired();
    error ExtendNotForward();
    error CheckpointIncomplete();

    constructor(MockERC20V2 _token, uint256 _maxtime, uint256 _loopCap) {
        token = _token;
        MAXTIME = _maxtime;
        loopCap = _loopCap;
        globalPoint.ts = block.timestamp;
        lastWalkEnd = block.timestamp;
        globalHistory.push(globalPoint);
    }

    function _cap() internal view returns (uint256) {
        return loopCap == 0 ? 100000 : loopCap;
    }

    function _walk(Point memory g, uint256 nowTs) internal view returns (Point memory out, uint256 t) {
        t = g.ts;
        uint256 tWeek = (t / WEEK) * WEEK;
        uint256 cap = _cap();
        for (uint256 i = 0; i < cap; i++) {
            tWeek += WEEK;
            int256 dSlope = 0;
            if (tWeek > nowTs) {
                tWeek = nowTs;
            } else {
                dSlope = slopeChanges[tWeek];
            }
            g.bias -= g.slope * int256(tWeek - t);
            g.slope += dSlope;
            t = tWeek;
            if (t == nowTs) break;
        }
        out = g;
    }

    function _checkpoint(address user, Locked memory oldL, Locked memory newL) internal {
        uint256 nowTs = block.timestamp;
        Point memory uOld;
        Point memory uNew;
        if (oldL.amount > 0 && oldL.end > nowTs) {
            uOld.slope = int256(oldL.amount / MAXTIME);
            uOld.bias = uOld.slope * int256(oldL.end - nowTs);
        }
        if (newL.amount > 0 && newL.end > nowTs) {
            uNew.slope = int256(newL.amount / MAXTIME);
            uNew.bias = uNew.slope * int256(newL.end - nowTs);
        }

        (Point memory g, uint256 walkEnd) = _walk(globalPoint, nowTs);
        lastWalkEnd = walkEnd;
        checkpointLag = nowTs - walkEnd;
        if (loopCap == 0 && walkEnd != nowTs) revert CheckpointIncomplete();
        // Legacy behaviour kept on purpose: ts stamped `now` even when
        // the walk truncated short of it. checkpointLag is the tell.
        g.ts = nowTs;
        g.slope += uNew.slope - uOld.slope;
        g.bias += uNew.bias - uOld.bias;
        if (g.bias < 0) g.bias = 0;
        if (g.slope < 0) g.slope = 0;
        globalPoint = g;
        globalHistory.push(g);

        if (oldL.end > nowTs) slopeChanges[oldL.end] += uOld.slope;
        if (newL.end > nowTs) slopeChanges[newL.end] -= uNew.slope;

        Point memory up = Point(uNew.bias, uNew.slope, nowTs);
        userPoint[user] = up;
        userHistory[user].push(up);
    }

    function lock(uint256 amount, uint256 unlockTime) external {
        if (amount == 0) revert ZeroAmount();
        Locked memory oldL = locked[msg.sender];
        if (oldL.amount != 0) revert ExistingLock();
        uint256 end = (unlockTime / WEEK) * WEEK;
        if (end <= block.timestamp) revert UnlockTooSoon();
        if (end > block.timestamp + MAXTIME) revert UnlockTooFar();
        Locked memory newL = Locked(amount, end);
        locked[msg.sender] = newL;
        _checkpoint(msg.sender, oldL, newL);
        token.transferFrom(msg.sender, address(this), amount);
    }

    function increaseAmount(uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        Locked memory oldL = locked[msg.sender];
        if (oldL.amount == 0) revert NoLock();
        if (oldL.end <= block.timestamp) revert LockExpired();
        Locked memory newL = Locked(oldL.amount + amount, oldL.end);
        locked[msg.sender] = newL;
        _checkpoint(msg.sender, oldL, newL);
        token.transferFrom(msg.sender, address(this), amount);
    }

    function increaseUnlockTime(uint256 unlockTime) external {
        Locked memory oldL = locked[msg.sender];
        if (oldL.amount == 0) revert NoLock();
        if (oldL.end <= block.timestamp) revert LockExpired();
        uint256 end = (unlockTime / WEEK) * WEEK;
        if (end <= oldL.end) revert ExtendNotForward();
        if (end > block.timestamp + MAXTIME) revert UnlockTooFar();
        Locked memory newL = Locked(oldL.amount, end);
        locked[msg.sender] = newL;
        _checkpoint(msg.sender, oldL, newL);
    }

    function withdraw() external {
        Locked memory oldL = locked[msg.sender];
        if (oldL.amount == 0) revert NoLock();
        if (block.timestamp < oldL.end) revert NotExpired();
        Locked memory newL = Locked(0, 0);
        locked[msg.sender] = newL;
        _checkpoint(msg.sender, oldL, newL);
        token.transfer(msg.sender, oldL.amount);
    }

    function balanceOf(address user) public view returns (uint256) {
        Point memory p = userPoint[user];
        int256 v = p.bias - p.slope * int256(block.timestamp - p.ts);
        return v > 0 ? uint256(v) : 0;
    }

    function totalSupply() public view returns (uint256) {
        (Point memory g,) = _walk(globalPoint, block.timestamp);
        return g.bias > 0 ? uint256(g.bias) : 0;
    }

    /// @notice Exact per-user history: last point at or before t,
    ///         extrapolated along its (constant) slope.
    function balanceOfAt(address user, uint256 t) public view returns (uint256) {
        Point[] storage h = userHistory[user];
        for (uint256 i = h.length; i > 0; i--) {
            Point memory p = h[i - 1];
            if (p.ts <= t) {
                int256 v = p.bias - p.slope * int256(t - p.ts);
                return v > 0 ? uint256(v) : 0;
            }
        }
        return 0;
    }

    /// @notice Naive global interpolation: bias - slope*dt from the
    ///         last historical point, ignoring slopeChanges. NOT
    ///         exact once locks expire inside the interval.
    function totalSupplyAtNaive(uint256 t) public view returns (uint256) {
        for (uint256 i = globalHistory.length; i > 0; i--) {
            Point memory p = globalHistory[i - 1];
            if (p.ts <= t) {
                int256 v = p.bias - p.slope * int256(t - p.ts);
                return v > 0 ? uint256(v) : 0;
            }
        }
        return 0;
    }

    /// @notice Exact historical total: walk slopeChanges forward from
    ///         the historical point (Curve supply_at style).
    function totalSupplyAt(uint256 t) public view returns (uint256) {
        for (uint256 i = globalHistory.length; i > 0; i--) {
            Point memory p = globalHistory[i - 1];
            if (p.ts <= t) {
                (Point memory g,) = _walk(p, t);
                return g.bias > 0 ? uint256(g.bias) : 0;
            }
        }
        return 0;
    }
}

contract VeV2Handler is Test {
    VoteEscrowV2 public ve;
    MockERC20V2 public token;
    address[] public actors;

    uint256 public ghostLocked;
    uint256 public ghostEarlyWithdrawSuccess;
    uint256 public ghostExtendDecrease;
    uint256 public ghostWarpIncrease;
    uint256 public ghostLagSeen;

    constructor(VoteEscrowV2 _ve, MockERC20V2 _token, address[] memory _actors) {
        ve = _ve;
        token = _token;
        actors = _actors;
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % actors.length];
    }

    function lock(uint256 seed, uint256 amount, uint256 durationWeeks) external {
        address a = _actor(seed);
        amount = bound(amount, 1, 1e22);
        uint256 dur = bound(durationWeeks, 1, 208) * 1 weeks;
        vm.prank(a);
        try ve.lock(amount, block.timestamp + dur) {
            ghostLocked += amount;
            if (ve.checkpointLag() != 0) ghostLagSeen++;
        } catch {}
    }

    function increase(uint256 seed, uint256 amount) external {
        address a = _actor(seed);
        amount = bound(amount, 1, 1e22);
        uint256 before = ve.balanceOf(a);
        vm.prank(a);
        try ve.increaseAmount(amount) {
            ghostLocked += amount;
            if (ve.balanceOf(a) < before) ghostExtendDecrease++;
        } catch {}
    }

    function extend(uint256 seed, uint256 extraWeeks) external {
        address a = _actor(seed);
        (, uint256 end) = ve.locked(a);
        if (end == 0) return;
        uint256 newEnd = end + bound(extraWeeks, 1, 208) * 1 weeks;
        uint256 before = ve.balanceOf(a);
        vm.prank(a);
        try ve.increaseUnlockTime(newEnd) {
            if (ve.balanceOf(a) < before) ghostExtendDecrease++;
        } catch {}
    }

    function withdraw(uint256 seed) external {
        address a = _actor(seed);
        (uint256 amt, uint256 end) = ve.locked(a);
        bool early = amt > 0 && block.timestamp < end;
        vm.prank(a);
        try ve.withdraw() {
            if (early) ghostEarlyWithdrawSuccess++;
            ghostLocked -= amt;
        } catch {}
    }

    function warp(uint256 dt) external {
        uint256[] memory before = new uint256[](actors.length);
        for (uint256 i = 0; i < actors.length; i++) {
            before[i] = ve.balanceOf(actors[i]);
        }
        // V2: warps up to 300 weeks, past the legacy 255-step cap.
        vm.warp(block.timestamp + bound(dt, 0, 300 weeks));
        for (uint256 i = 0; i < actors.length; i++) {
            if (ve.balanceOf(actors[i]) > before[i]) ghostWarpIncrease++;
        }
    }
}

contract VoteEscrowInvariantV2Test is StdInvariant, Test {
    MockERC20V2 token;
    VoteEscrowV2 ve; // fixed walk (loopCap = 0), MAXTIME 208 weeks
    VeV2Handler handler;
    address[] actors;
    uint256 constant MINT = 1e26;
    uint256 constant M208 = 208 weeks;

    function setUp() public {
        vm.warp(100 weeks);
        token = new MockERC20V2();
        ve = new VoteEscrowV2(token, M208, 0);
        for (uint256 i = 0; i < 3; i++) {
            address a = address(uint160(0xA11CE + i));
            actors.push(a);
            token.mint(a, MINT);
            vm.prank(a);
            token.approve(address(ve), type(uint256).max);
        }
        handler = new VeV2Handler(ve, token, actors);
        targetContract(address(handler));
    }

    function _sumPower(VoteEscrowV2 _ve, address[] memory who) internal view returns (uint256 s) {
        for (uint256 i = 0; i < who.length; i++) {
            s += _ve.balanceOf(who[i]);
        }
    }

    function _fresh(uint256 maxtime, uint256 cap, uint256 nActors)
        internal
        returns (MockERC20V2 t, VoteEscrowV2 v, address[] memory who)
    {
        t = new MockERC20V2();
        v = new VoteEscrowV2(t, maxtime, cap);
        who = new address[](nActors);
        for (uint256 i = 0; i < nActors; i++) {
            who[i] = address(uint160(0xB0B0 + i));
            t.mint(who[i], MINT);
            vm.prank(who[i]);
            t.approve(address(v), type(uint256).max);
        }
    }

    // ---------- invariants (fixed walk, 300-week warps) ----------

    function invariant_totalEqualsSum() public view {
        assertEq(ve.totalSupply(), _sumPower(ve, actors));
    }

    function invariant_conservation() public view {
        assertEq(token.balanceOf(address(ve)), handler.ghostLocked());
    }

    function invariant_powerBound() public view {
        for (uint256 i = 0; i < actors.length; i++) {
            (uint256 amt, uint256 end) = ve.locked(actors[i]);
            uint256 p = ve.balanceOf(actors[i]);
            assertLe(p, amt);
            if (amt == 0 || block.timestamp >= end) assertEq(p, 0);
        }
    }

    function invariant_noViolations() public view {
        assertEq(handler.ghostEarlyWithdrawSuccess(), 0);
        assertEq(handler.ghostExtendDecrease(), 0);
        assertEq(handler.ghostWarpIncrease(), 0);
        assertEq(handler.ghostLagSeen(), 0); // fixed walk never lags
    }

    // ---------- A. 255-step truncation ----------

    /// Finding sequence on V1 parameters: equality survives, the
    /// stored timestamp does not. Lag is exactly the overshoot.
    function testA_legacy208_gap256_equalitySurvivesLagLies() public {
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 255, 2);
        uint256 amt = M208 * 1000; // slope 1000
        vm.prank(who[0]);
        v.lock(amt, block.timestamp + 208 weeks);
        vm.warp(block.timestamp + 256 weeks); // empty jump past the cap
        vm.prank(who[1]);
        v.lock(amt, block.timestamp + 2 weeks);
        // True sum and reported total both 2sW: bias/slope hit zero
        // at week 208, long before the walk truncated at 255.
        assertEq(_sumPower(v, who), 2000 * 1 weeks);
        assertEq(v.totalSupply(), 2000 * 1 weeks);
        // But the walk stopped 1 week short and ts claims otherwise.
        assertEq(v.checkpointLag(), 1 weeks);
        assertEq(v.lastWalkEnd(), block.timestamp - 1 weeks);
        (,, uint256 gts) = v.globalPoint();
        assertEq(gts, block.timestamp);
    }

    /// Same sequence with MAXTIME beyond the cap: equality breaks by
    /// exactly residualSlope * lag.
    function testA_legacy300_gap256_breaksByResidualSlopeTimesLag() public {
        uint256 m300 = 300 weeks;
        (, VoteEscrowV2 v, address[] memory who) = _fresh(m300, 255, 2);
        uint256 amt = m300 * 1000; // slope 1000
        vm.prank(who[0]);
        v.lock(amt, block.timestamp + 256 weeks);
        vm.warp(block.timestamp + 256 weeks); // lock expires exactly now
        assertEq(v.balanceOf(who[0]), 0);
        vm.prank(who[1]);
        v.lock(amt, block.timestamp + 2 weeks);
        assertEq(_sumPower(v, who), 2000 * 1 weeks); // true: 2sW
        assertEq(v.totalSupply(), 3000 * 1 weeks); // reported: 3sW
        assertEq(v.checkpointLag(), 1 weeks);
        assertEq(v.totalSupply() - _sumPower(v, who), 1000 * v.checkpointLag());
    }

    /// Fix comparison: unbounded walk, same breaking sequence, exact.
    function testA_fixed300_gap256_reconciles() public {
        uint256 m300 = 300 weeks;
        (, VoteEscrowV2 v, address[] memory who) = _fresh(m300, 0, 2);
        uint256 amt = m300 * 1000;
        vm.prank(who[0]);
        v.lock(amt, block.timestamp + 256 weeks);
        vm.warp(block.timestamp + 256 weeks);
        vm.prank(who[1]);
        v.lock(amt, block.timestamp + 2 weeks);
        assertEq(v.totalSupply(), 2000 * 1 weeks);
        assertEq(v.totalSupply(), _sumPower(v, who));
        assertEq(v.checkpointLag(), 0);
        assertEq(v.lastWalkEnd(), block.timestamp);
    }

    /// Legacy cap is safe iff MAXTIME < cap: any gap, any duration.
    function testFuzzA_legacy208_anyGapReconciles(uint256 gapWeeks, uint256 durWeeks) public {
        gapWeeks = bound(gapWeeks, 0, 600);
        durWeeks = bound(durWeeks, 1, 208);
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 255, 2);
        uint256 amt = M208 * 1000;
        vm.prank(who[0]);
        v.lock(amt, block.timestamp + 208 weeks);
        vm.warp(block.timestamp + gapWeeks * 1 weeks);
        vm.prank(who[1]);
        v.lock(amt, block.timestamp + durWeeks * 1 weeks);
        assertEq(v.totalSupply(), _sumPower(v, who));
        uint256 expectedLag = gapWeeks > 255 ? (gapWeeks - 255) * 1 weeks : 0;
        assertEq(v.checkpointLag(), expectedLag);
    }

    /// Fixed walk reconciles even when MAXTIME exceeds the old cap.
    function testFuzzA_fixed300_anyGapReconciles(uint256 gapWeeks, uint256 durWeeks) public {
        gapWeeks = bound(gapWeeks, 0, 600);
        durWeeks = bound(durWeeks, 1, 300);
        uint256 m300 = 300 weeks;
        (, VoteEscrowV2 v, address[] memory who) = _fresh(m300, 0, 2);
        uint256 amt = m300 * 1000;
        vm.prank(who[0]);
        v.lock(amt, block.timestamp + 300 weeks);
        vm.warp(block.timestamp + gapWeeks * 1 weeks);
        vm.prank(who[1]);
        v.lock(amt, block.timestamp + durWeeks * 1 weeks);
        assertEq(v.totalSupply(), _sumPower(v, who));
        assertEq(v.checkpointLag(), 0);
    }

    // ---------- B. split-lock loss bound ----------

    function testB_splitExactMultiplesLoseZero() public {
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 0, 5);
        vm.prank(who[0]);
        v.lock(M208 * 8000, block.timestamp + 100 weeks); // slope 8000
        uint256 splitSum = 0;
        for (uint256 i = 1; i < 5; i++) {
            vm.prank(who[i]);
            v.lock(M208 * 2000, block.timestamp + 100 weeks); // slope 2000
            splitSum += v.balanceOf(who[i]);
        }
        // Not strict: splitting exact multiples loses nothing.
        assertEq(splitSum, v.balanceOf(who[0]));
    }

    function testB_dustSplitLosesEverything() public {
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 0, 21);
        vm.prank(who[0]);
        v.lock(M208 * 10, block.timestamp + 208 weeks); // slope 10
        uint256 single = v.balanceOf(who[0]);
        assertEq(single, 10 * 208 weeks);
        uint256 splitSum = 0;
        for (uint256 i = 1; i < 21; i++) {
            vm.prank(who[i]);
            v.lock(M208 / 2, block.timestamp + 208 weeks); // slope 0
            splitSum += v.balanceOf(who[i]);
        }
        assertEq(splitSum, 0); // same total principal, zero power
        assertEq(single - splitSum, 10 * 208 weeks);
    }

    /// 0 <= single - split = deltaSlope * D, deltaSlope <= n - 1.
    /// Splitting never amplifies.
    function testFuzzB_splitLossBound(uint256 amount, uint256 n, uint256 durWeeks) public {
        amount = bound(amount, 8, 1e24);
        n = bound(n, 2, 8);
        durWeeks = bound(durWeeks, 1, 208);
        uint256 d = durWeeks * 1 weeks;
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 0, n + 1);
        vm.prank(who[0]);
        v.lock(amount, block.timestamp + d);
        uint256 single = v.balanceOf(who[0]);
        uint256 piece = amount / n;
        uint256 splitSum = 0;
        uint256 splitSlope = 0;
        for (uint256 i = 1; i <= n; i++) {
            uint256 ai = i == 1 ? amount - piece * (n - 1) : piece;
            vm.prank(who[i]);
            v.lock(ai, block.timestamp + d);
            splitSum += v.balanceOf(who[i]);
            splitSlope += ai / M208;
        }
        uint256 deltaSlope = amount / M208 - splitSlope;
        assertLe(splitSum, single); // never amplifies
        assertEq(single - splitSum, deltaSlope * d); // exact loss
        assertLe(deltaSlope, n - 1);
        assertLe(single - splitSum, (n - 1) * d); // the bound
        // Single lock vs ideal A*D/MAXTIME: loses (A mod M)*D/M < D.
        assertEq(amount * d - single * M208, (amount % M208) * d);
        assertLt(amount * d - single * M208, M208 * d);
    }

    /// Week-rounding loss is slope * rounded-away seconds, < slope*W.
    function testB_weekRoundingLossBound() public {
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 0, 1);
        vm.warp(block.timestamp + 1 days); // off-alignment
        uint256 amt = M208 * 1000; // slope 1000
        uint256 ask = block.timestamp + 100 weeks + 5 days;
        vm.prank(who[0]);
        v.lock(amt, ask);
        (, uint256 end) = v.locked(who[0]);
        uint256 roundedAway = ask - end;
        assertGt(roundedAway, 0);
        assertLt(roundedAway, 1 weeks);
        uint256 idealAtAsk = 1000 * (ask - block.timestamp);
        assertEq(idealAtAsk - v.balanceOf(who[0]), 1000 * roundedAway);
        assertLt(idealAtAsk - v.balanceOf(who[0]), 1000 * 1 weeks);
    }

    // ---------- C. historical interpolation ----------

    function testC_balanceOfAtExactAcrossActions() public {
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 0, 1);
        uint256 t0 = block.timestamp;
        uint256 amt = M208 * 1000; // slope 1000
        vm.prank(who[0]);
        v.lock(amt, t0 + 52 weeks);
        vm.warp(t0 + 10 weeks);
        assertEq(v.balanceOf(who[0]), 42_000 * 1 weeks);
        vm.prank(who[0]);
        v.increaseAmount(amt); // slope 2000 from t0+10w
        assertEq(v.balanceOf(who[0]), 84_000 * 1 weeks);
        vm.warp(t0 + 20 weeks);
        // Past queries follow the trajectory that was live then.
        assertEq(v.balanceOfAt(who[0], t0), 52_000 * 1 weeks);
        assertEq(v.balanceOfAt(who[0], t0 + 5 weeks), 47_000 * 1 weeks);
        // Query at the exact action timestamp: post-action point.
        assertEq(v.balanceOfAt(who[0], t0 + 10 weeks), 84_000 * 1 weeks);
        assertEq(v.balanceOfAt(who[0], t0 + 20 weeks), v.balanceOf(who[0]));
        assertEq(v.balanceOfAt(who[0], t0 - 1), 0); // before first lock
    }

    function testC_naiveTotalInterpolationErrorExact() public {
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 0, 2);
        uint256 t0 = block.timestamp;
        uint256 amt = M208 * 1000; // slope 1000 each
        vm.prank(who[0]);
        v.lock(amt, t0 + 10 weeks);
        vm.prank(who[1]);
        v.lock(amt, t0 + 100 weeks);
        uint256 t = t0 + 50 weeks; // lock0 expired 40 weeks ago
        // True total at t: only lock1, 50 weeks left.
        assertEq(v.totalSupplyAt(t), 50_000 * 1 weeks);
        // Naive: bias 110kW - slope 2000 * 50w = 10kW. Underestimate
        // by exactly slope_expired * (t - end_expired) = 1000 * 40w.
        assertEq(v.totalSupplyAtNaive(t), 10_000 * 1 weeks);
        assertEq(v.totalSupplyAt(t) - v.totalSupplyAtNaive(t), 1000 * 40 weeks);
        // Before any expiry inside the interval, naive is exact.
        assertEq(v.totalSupplyAtNaive(t0 + 5 weeks), v.totalSupplyAt(t0 + 5 weeks));
        // And the exact walk agrees with live totalSupply at now.
        vm.warp(t);
        assertEq(v.totalSupplyAt(t), v.totalSupply());
        assertEq(v.totalSupply(), _sumPower(v, who));
    }

    /// Extend only-increases is same-instant; cross-time it can sit
    /// below the historical peak.
    function testC_extendCrossTimeBelowPeak() public {
        (, VoteEscrowV2 v, address[] memory who) = _fresh(M208, 0, 1);
        uint256 t0 = block.timestamp;
        uint256 amt = M208 * 1000;
        vm.prank(who[0]);
        v.lock(amt, t0 + 52 weeks);
        uint256 peak = v.balanceOf(who[0]);
        assertEq(peak, 52_000 * 1 weeks);
        vm.warp(t0 + 51 weeks);
        uint256 before = v.balanceOf(who[0]);
        assertEq(before, 1000 * 1 weeks);
        vm.prank(who[0]);
        v.increaseUnlockTime(block.timestamp + 52 weeks);
        assertGt(v.balanceOf(who[0]), before); // same-instant: increases
        assertEq(v.balanceOf(who[0]), peak); // back to peak, not above
        vm.warp(block.timestamp + 1 weeks);
        assertLt(v.balanceOf(who[0]), peak); // cross-time: below peak
        assertEq(v.balanceOfAt(who[0], t0), peak); // history intact
    }

    /// Real Curve MAXTIME = 4*365 days, not 208 weeks.
    function testC_maxtime1460Days() public {
        uint256 m1460 = 4 * 365 days;
        (, VoteEscrowV2 v, address[] memory who) = _fresh(m1460, 0, 1);
        uint256 amt = m1460 * 1000; // slope 1000
        vm.prank(who[0]);
        v.lock(amt, block.timestamp + m1460);
        (, uint256 end) = v.locked(who[0]);
        assertLe(end - block.timestamp, m1460);
        assertEq(end % 1 weeks, 0);
        assertEq(v.balanceOf(who[0]), 1000 * (end - block.timestamp));
        assertLe(v.balanceOf(who[0]), amt);
        assertEq(v.totalSupply(), v.balanceOf(who[0]));
    }
}
