// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @title VestingInvariantV2 — linear vesting + cliff + revoke
/// @notice Single-file fixture: MockERC20V2 + minimal LinearVestingV2
/// (beneficiary, start, cliff, duration, linear release, revocable revoke,
/// released accounting) + share-based MultiVestingV2, all injected.
/// @dev Quantifier discipline: conservation/monotonicity are arbitrary-
/// sequence invariants; piecewise vested(t) is pinned by exact unit values
/// plus fuzz slope/bound properties (not by re-deriving the same formula);
/// same-block ordering and degenerate schedules are exact characterizations.
/// @dev Key findings pinned by tests:
/// 1. Same-block release/revoke order does NOT change final totals:
///    beneficiary ends with vested(t)-released either way, owner reclaims
///    the rest. Revoke freezes vested; it does not claw back vested funds.
/// 2. cliff > duration: with cliff checked first, vested jumps 0 -> total
///    at cliff (end-of-duration is unreachable as a partial state). With
///    end checked first the cliff would be silently meaningless.
/// 3. duration == 0 degenerates to instant-at-cliff, no division by zero.
/// 4. Release sequences telescope exactly: cumulative released after any
///    sequence of releases at times t_i equals vested(t_last) to the wei;
///    floor-division dust is intermediate only, final release pays total.
/// 5. Share-based multi-beneficiary vesting strands dust: each share is
///    floored independently, sum(releasable) <= vestedTotal with stranded
///    dust < nBeneficiaries wei, stranded only absent revoke/sweep; revoke sweeps dust to owner.
/// 6. Revoke reclaims balance - (frozenVested - released): stray donations
///    sent to the vesting contract are swept to the owner on revoke, and
///    are otherwise stranded forever (release only pays allocation math).

contract MockERC20V2 {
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

    function transfer(address to, uint256 amount) public virtual returns (bool) {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) public virtual returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) allowance[from][msg.sender] = allowed - amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

/// @notice Minimal linear vesting. Allocation `total` is fixed at
/// construction and must be funded exactly; vested math never reads
/// balance, so donations do not change the schedule (finding 6).
contract LinearVestingV2 {
    MockERC20V2 public immutable token;
    address public immutable owner;
    address public immutable beneficiary;
    uint256 public immutable total;
    uint256 public immutable start;
    uint256 public immutable cliff; // absolute timestamp
    uint256 public immutable duration;
    bool public immutable revocable;

    uint256 public released;
    bool public revoked;
    uint256 public frozenVested; // vested at revoke instant
    uint256 public reclaimed; // cumulative swept back to owner

    constructor(
        MockERC20V2 token_,
        address owner_,
        address beneficiary_,
        uint256 total_,
        uint256 start_,
        uint256 cliffDuration,
        uint256 duration_,
        bool revocable_
    ) {
        token = token_;
        owner = owner_;
        beneficiary = beneficiary_;
        total = total_;
        start = start_;
        cliff = start_ + cliffDuration;
        duration = duration_;
        revocable = revocable_;
    }

    function vestedAmount(uint256 t) public view virtual returns (uint256) {
        if (revoked) return frozenVested;
        if (t < cliff) return 0; // cliff first: finding 2
        if (duration == 0) return total; // finding 3
        if (t >= start + duration) return total;
        if (t <= start) return 0;
        return (total * (t - start)) / duration;
    }

    function releasable() public view returns (uint256) {
        return vestedAmount(block.timestamp) - released;
    }

    function release() public virtual returns (uint256 amount) {
        amount = releasable();
        released += amount;
        if (amount > 0) token.transfer(beneficiary, amount);
    }

    function revoke() public virtual returns (uint256 reclaim) {
        require(msg.sender == owner, "not owner");
        require(revocable, "not revocable");
        require(!revoked, "already revoked");
        frozenVested = vestedAmount(block.timestamp);
        revoked = true;
        reclaim = token.balanceOf(address(this)) - (frozenVested - released);
        reclaimed += reclaim;
        if (reclaim > 0) token.transfer(owner, reclaim);
    }
}

/// @notice Share-based multi-beneficiary variant sharing one schedule.
/// Per-user vested = floor(vestedTotal * share / totalShares): finding 5.
contract MultiVestingV2 {
    MockERC20V2 public immutable token;
    address public immutable owner;
    uint256 public immutable total;
    uint256 public immutable start;
    uint256 public immutable cliff;
    uint256 public immutable duration;
    uint256 public immutable totalShares;

    address[] public beneficiaries;
    mapping(address => uint256) public shares;
    mapping(address => uint256) public released;
    bool public revoked;
    uint256 public frozenVested;
    uint256 public reclaimed;

    constructor(
        MockERC20V2 token_,
        address owner_,
        uint256 total_,
        uint256 start_,
        uint256 cliffDuration,
        uint256 duration_,
        address[] memory beneficiaries_,
        uint256[] memory shares_
    ) {
        require(beneficiaries_.length == shares_.length, "length");
        token = token_;
        owner = owner_;
        total = total_;
        start = start_;
        cliff = start_ + cliffDuration;
        duration = duration_;
        uint256 ts;
        for (uint256 i = 0; i < beneficiaries_.length; i++) {
            require(shares_[i] > 0, "zero share");
            require(shares[beneficiaries_[i]] == 0, "dup");
            beneficiaries.push(beneficiaries_[i]);
            shares[beneficiaries_[i]] = shares_[i];
            ts += shares_[i];
        }
        totalShares = ts;
    }

    function vestedTotal(uint256 t) public view returns (uint256) {
        if (revoked) return frozenVested;
        if (t < cliff) return 0;
        if (duration == 0) return total;
        if (t >= start + duration) return total;
        if (t <= start) return 0;
        return (total * (t - start)) / duration;
    }

    function vestedOf(address user, uint256 t) public view returns (uint256) {
        return (vestedTotal(t) * shares[user]) / totalShares;
    }

    function release(address user) external returns (uint256 amount) {
        amount = vestedOf(user, block.timestamp) - released[user];
        released[user] += amount;
        if (amount > 0) token.transfer(user, amount);
    }

    function revoke() public virtual returns (uint256 reclaim) {
        require(msg.sender == owner, "not owner");
        require(!revoked, "already revoked");
        frozenVested = vestedTotal(block.timestamp);
        revoked = true;
        uint256 owed;
        for (uint256 i = 0; i < beneficiaries.length; i++) {
            owed += vestedOf(beneficiaries[i], block.timestamp) - released[beneficiaries[i]];
        }
        reclaim = token.balanceOf(address(this)) - owed;
        reclaimed += reclaim;
        if (reclaim > 0) token.transfer(owner, reclaim);
    }
}

contract VestingHandlerV2 is Test {
    LinearVestingV2 public vesting;
    MockERC20V2 public token;
    address public owner;
    uint256 public ghostReleasedCheckpoint;
    uint256 public ghostRevokeCount;
    uint256 public ghostReleaseCount;

    constructor(LinearVestingV2 vesting_, MockERC20V2 token_, address owner_) {
        vesting = vesting_;
        token = token_;
        owner = owner_;
    }

    function warp(uint256 dt) external {
        dt = bound(dt, 0, 400 days);
        vm.warp(block.timestamp + dt);
    }

    function release() external {
        uint256 before = vesting.released();
        vesting.release();
        ghostReleaseCount++;
        // Telescoping: after any release, cumulative == vested(now) exact.
        assertEq(vesting.released(), vesting.vestedAmount(block.timestamp), "telescope");
        assertGe(vesting.released(), before, "released monotonic");
        ghostReleasedCheckpoint = vesting.released();
    }

    function revoke() external {
        if (vesting.revoked()) return;
        vm.prank(owner);
        vesting.revoke();
        ghostRevokeCount++;
        // Conservation at the revoke instant.
        assertEq(
            vesting.released() + vesting.reclaimed() + token.balanceOf(address(vesting)),
            vesting.total(),
            "revoke conservation"
        );
    }
}

contract VestingInvariantV2Test is StdInvariant, Test {
    MockERC20V2 internal token;
    LinearVestingV2 internal vesting;
    VestingHandlerV2 internal handler;
    address internal owner = address(0xA11CE);
    address internal beneficiary = address(0xB0B);
    uint256 internal constant TOTAL = 1_000_000 ether;
    uint256 internal constant START = 1_700_000_000;
    uint256 internal constant CLIFF_DUR = 180 days;
    uint256 internal constant DURATION = 720 days;

    function setUp() public {
        token = new MockERC20V2("VEST");
        vesting = new LinearVestingV2(token, owner, beneficiary, TOTAL, START, CLIFF_DUR, DURATION, true);
        token.mint(address(vesting), TOTAL);
        vm.warp(START);
        handler = new VestingHandlerV2(vesting, token, owner);
        targetContract(address(handler));
        bytes4[] memory selectors = new bytes4[](3);
        selectors[0] = VestingHandlerV2.warp.selector;
        selectors[1] = VestingHandlerV2.release.selector;
        selectors[2] = VestingHandlerV2.revoke.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
    }

    // ---------- invariants: arbitrary sequence ----------

    function invariant_conservation() public view {
        assertEq(
            vesting.released() + vesting.reclaimed() + token.balanceOf(address(vesting)),
            TOTAL,
            "released+reclaimed+balance=total"
        );
        assertEq(token.balanceOf(beneficiary), vesting.released(), "beneficiary=released");
    }

    function invariant_releasedBoundedMonotonic() public view {
        assertLe(vesting.released(), TOTAL, "released<=total");
        assertGe(vesting.released(), handler.ghostReleasedCheckpoint(), "monotonic vs checkpoint");
        assertLe(vesting.released(), vesting.vestedAmount(block.timestamp), "released<=vested");
    }

    function invariant_revokeFreezes() public view {
        if (vesting.revoked()) {
            assertEq(vesting.vestedAmount(block.timestamp + 10_000 days), vesting.frozenVested(), "frozen");
            assertLe(vesting.frozenVested(), TOTAL, "frozen<=total");
        }
    }

    // ---------- exact piecewise values ----------

    function test_piecewiseExact() public view {
        assertEq(vesting.vestedAmount(START - 1), 0);
        assertEq(vesting.vestedAmount(START + CLIFF_DUR - 1), 0, "cliff-1s");
        // At cliff: total * 180/720 = total/4 exactly.
        assertEq(vesting.vestedAmount(START + CLIFF_DUR), TOTAL / 4, "at cliff");
        assertEq(vesting.vestedAmount(START + 360 days), TOTAL / 2, "half");
        assertEq(vesting.vestedAmount(START + DURATION - 1), (TOTAL * (DURATION - 1)) / DURATION);
        assertEq(vesting.vestedAmount(START + DURATION), TOTAL, "at end");
        assertEq(vesting.vestedAmount(START + DURATION + 365 days), TOTAL, "after end");
    }

    function test_releaseTelescopesExact() public {
        vm.warp(START + CLIFF_DUR);
        assertEq(vesting.release(), TOTAL / 4);
        vm.warp(START + CLIFF_DUR + 1 days);
        uint256 second = vesting.release();
        assertEq(TOTAL / 4 + second, vesting.vestedAmount(block.timestamp), "cumulative=vested");
        // Same-block second release pays exactly zero, no dust drip.
        assertEq(vesting.release(), 0, "same block zero");
        vm.warp(START + DURATION);
        vesting.release();
        assertEq(vesting.released(), TOTAL, "final total exact");
        assertEq(token.balanceOf(address(vesting)), 0, "no stranded dust");
    }

    // ---------- same-block ordering: finding 1 ----------

    function _freshVesting() internal returns (LinearVestingV2 v, MockERC20V2 t) {
        t = new MockERC20V2("V");
        v = new LinearVestingV2(t, owner, beneficiary, TOTAL, START, CLIFF_DUR, DURATION, true);
        t.mint(address(v), TOTAL);
    }

    function test_sameBlockReleaseThenRevoke() public {
        (LinearVestingV2 v, MockERC20V2 t) = _freshVesting();
        vm.warp(START + 360 days);
        v.release();
        vm.prank(owner);
        v.revoke();
        assertEq(t.balanceOf(beneficiary), TOTAL / 2, "beneficiary half");
        assertEq(t.balanceOf(owner), TOTAL / 2, "owner reclaims half");
        assertEq(t.balanceOf(address(v)), 0);
    }

    function test_sameBlockRevokeThenRelease() public {
        (LinearVestingV2 v, MockERC20V2 t) = _freshVesting();
        vm.warp(START + 360 days);
        vm.prank(owner);
        v.revoke();
        // Vested-but-unreleased survives revoke and remains claimable.
        assertEq(v.releasable(), TOTAL / 2, "frozen claimable");
        vm.warp(START + 720 days);
        assertEq(v.releasable(), TOTAL / 2, "still frozen after end");
        v.release();
        assertEq(t.balanceOf(beneficiary), TOTAL / 2, "same beneficiary total");
        assertEq(t.balanceOf(owner), TOTAL / 2, "same owner total");
        assertEq(t.balanceOf(address(v)), 0);
    }

    function test_revokeAtCliffExact() public {
        (LinearVestingV2 v, MockERC20V2 t) = _freshVesting();
        vm.warp(START + CLIFF_DUR);
        vm.prank(owner);
        v.revoke();
        assertEq(v.frozenVested(), TOTAL / 4, "cliff instant vests quarter");
        v.release();
        assertEq(t.balanceOf(beneficiary), TOTAL / 4);
        assertEq(t.balanceOf(owner), (TOTAL * 3) / 4);
    }

    function test_revokeBeforeCliffAllReclaimed() public {
        (LinearVestingV2 v, MockERC20V2 t) = _freshVesting();
        vm.warp(START + CLIFF_DUR - 1);
        vm.prank(owner);
        v.revoke();
        assertEq(v.frozenVested(), 0);
        assertEq(v.release(), 0, "nothing ever claimable");
        assertEq(t.balanceOf(owner), TOTAL);
    }

    function test_revokeAfterEndReclaimsZero() public {
        (LinearVestingV2 v, MockERC20V2 t) = _freshVesting();
        vm.warp(START + DURATION + 1);
        vm.prank(owner);
        assertEq(v.revoke(), 0, "nothing to reclaim");
        v.release();
        assertEq(t.balanceOf(beneficiary), TOTAL);
    }

    function test_revokeGuards() public {
        (LinearVestingV2 v,) = _freshVesting();
        vm.expectRevert(bytes("not owner"));
        v.revoke();
        vm.prank(owner);
        v.revoke();
        vm.prank(owner);
        vm.expectRevert(bytes("already revoked"));
        v.revoke();

        MockERC20V2 t2 = new MockERC20V2("V2");
        LinearVestingV2 locked = new LinearVestingV2(t2, owner, beneficiary, TOTAL, START, CLIFF_DUR, DURATION, false);
        t2.mint(address(locked), TOTAL);
        vm.prank(owner);
        vm.expectRevert(bytes("not revocable"));
        locked.revoke();
    }

    // ---------- degenerate schedules: findings 2, 3 ----------

    function test_durationZeroInstantAtCliff() public {
        MockERC20V2 t = new MockERC20V2("V");
        LinearVestingV2 v = new LinearVestingV2(t, owner, beneficiary, TOTAL, START, CLIFF_DUR, 0, true);
        t.mint(address(v), TOTAL);
        assertEq(v.vestedAmount(START + CLIFF_DUR - 1), 0);
        assertEq(v.vestedAmount(START + CLIFF_DUR), TOTAL, "instant at cliff");
        vm.warp(START + CLIFF_DUR);
        assertEq(v.release(), TOTAL);
    }

    function test_cliffBeyondDurationJumps() public {
        MockERC20V2 t = new MockERC20V2("V");
        // cliff 800d > duration 720d: no partial state ever observable.
        LinearVestingV2 v = new LinearVestingV2(t, owner, beneficiary, TOTAL, START, 800 days, DURATION, true);
        t.mint(address(v), TOTAL);
        assertEq(v.vestedAmount(START + DURATION), 0, "end passed, cliff not reached: 0");
        assertEq(v.vestedAmount(START + 800 days - 1), 0);
        assertEq(v.vestedAmount(START + 800 days), TOTAL, "0 -> total jump at cliff");
    }

    function test_cliffZeroLinearFromStart() public {
        MockERC20V2 t = new MockERC20V2("V");
        LinearVestingV2 v = new LinearVestingV2(t, owner, beneficiary, TOTAL, START, 0, DURATION, true);
        t.mint(address(v), TOTAL);
        assertEq(v.vestedAmount(START), 0);
        assertEq(v.vestedAmount(START + 1 days), (TOTAL * 1 days) / DURATION);
    }

    // ---------- donation sweep: finding 6 ----------

    function test_donationSweptOnRevokeStrandedOtherwise() public {
        (LinearVestingV2 v, MockERC20V2 t) = _freshVesting();
        t.mint(address(v), 123 ether); // stray donation
        vm.warp(START + DURATION);
        v.release();
        assertEq(t.balanceOf(beneficiary), TOTAL, "donation not in schedule");
        assertEq(t.balanceOf(address(v)), 123 ether, "stranded absent revoke");

        (LinearVestingV2 v2, MockERC20V2 t2) = _freshVesting();
        t2.mint(address(v2), 123 ether);
        vm.warp(START + 360 days);
        vm.prank(owner);
        v2.revoke();
        assertEq(t2.balanceOf(owner), TOTAL / 2 + 123 ether, "donation swept to owner");
    }

    // ---------- multi-beneficiary dust: finding 5 ----------

    function _multi(uint256 total_, uint256[] memory shares_)
        internal
        returns (MultiVestingV2 m, MockERC20V2 t, address[] memory users)
    {
        t = new MockERC20V2("M");
        users = new address[](shares_.length);
        for (uint256 i = 0; i < shares_.length; i++) {
            users[i] = address(uint160(0x1000 + i));
        }
        m = new MultiVestingV2(t, owner, total_, START, CLIFF_DUR, DURATION, users, shares_);
        t.mint(address(m), total_);
    }

    function test_multiDustExact() public {
        uint256[] memory s = new uint256[](3);
        s[0] = 1;
        s[1] = 1;
        s[2] = 1;
        (MultiVestingV2 m, MockERC20V2 t, address[] memory users) = _multi(100, s);
        vm.warp(START + DURATION);
        for (uint256 i = 0; i < 3; i++) {
            assertEq(m.release(users[i]), 33, "floor share");
        }
        assertEq(t.balanceOf(address(m)), 1, "1 wei dust stranded forever");
        // Revoke after full vesting sweeps the dust to owner, not users.
        vm.prank(owner);
        assertEq(m.revoke(), 1, "dust to owner on revoke");
    }

    function test_multiRevokeConservation() public {
        uint256[] memory s = new uint256[](2);
        s[0] = 3;
        s[1] = 1;
        (MultiVestingV2 m, MockERC20V2 t, address[] memory users) = _multi(TOTAL, s);
        vm.warp(START + 360 days); // vestedTotal = TOTAL/2
        m.release(users[0]);
        vm.prank(owner);
        m.revoke();
        m.release(users[1]);
        uint256 paid = t.balanceOf(users[0]) + t.balanceOf(users[1]);
        assertEq(paid + t.balanceOf(owner) + t.balanceOf(address(m)), TOTAL, "conservation");
        assertEq(t.balanceOf(users[0]), (TOTAL / 2) * 3 / 4, "3/4 of half");
        assertEq(t.balanceOf(users[1]), (TOTAL / 2) / 4, "1/4 of half");
    }

    // ---------- fuzz properties ----------

    function testFuzz_vestedMonotonicSlopeBound(uint256 t1, uint256 dt) public view {
        t1 = bound(t1, START, START + DURATION + 365 days);
        dt = bound(dt, 0, 365 days);
        uint256 v1 = vesting.vestedAmount(t1);
        uint256 v2 = vesting.vestedAmount(t1 + dt);
        assertGe(v2, v1, "monotonic in t");
        assertLe(v2, TOTAL, "bounded");
        // Slope bound outside cliff jump: only assert when both past cliff.
        if (t1 >= START + CLIFF_DUR) {
            assertLe(v2 - v1, (TOTAL * dt) / DURATION + 1, "slope bound");
        }
    }

    function testFuzz_releaseSequenceTelescopes(uint256 seed) public {
        (LinearVestingV2 v, MockERC20V2 t) = _freshVesting();
        uint256 now_ = START;
        for (uint256 i = 0; i < 8; i++) {
            uint256 step = uint256(keccak256(abi.encode(seed, i))) % (120 days);
            now_ += step;
            vm.warp(now_);
            v.release();
            assertEq(v.released(), v.vestedAmount(now_), "cumulative=vested exact");
            assertEq(t.balanceOf(beneficiary), v.released());
        }
        vm.warp(START + DURATION);
        v.release();
        assertEq(v.released(), TOTAL, "ends at total, zero dust");
    }

    function testFuzz_revokeAtAnyTimeConserves(uint256 dt, bool releaseFirst) public {
        (LinearVestingV2 v, MockERC20V2 t) = _freshVesting();
        dt = bound(dt, 0, DURATION + 365 days);
        vm.warp(START + dt);
        if (releaseFirst) v.release();
        vm.prank(owner);
        v.revoke();
        uint256 frozen = v.frozenVested();
        vm.warp(START + dt + 1000 days);
        v.release();
        assertEq(t.balanceOf(beneficiary), frozen, "beneficiary gets exactly frozen");
        assertEq(t.balanceOf(owner), TOTAL - frozen, "owner gets remainder");
        assertEq(t.balanceOf(address(v)), 0, "nothing stranded");
    }

    function testFuzz_multiDustBounded(uint256 total_, uint8 n_) public {
        total_ = bound(total_, 1, 1e24);
        uint256 n = bound(uint256(n_), 1, 16);
        uint256[] memory s = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            s[i] = i + 1;
        }
        (MultiVestingV2 m, MockERC20V2 t, address[] memory users) = _multi(total_, s);
        vm.warp(START + DURATION);
        uint256 paid;
        for (uint256 i = 0; i < n; i++) {
            paid += m.release(users[i]);
        }
        assertLe(paid, total_, "never overpay");
        assertLt(total_ - paid, n, "dust < nBeneficiaries");
        assertEq(t.balanceOf(address(m)), total_ - paid, "dust is the residue");
    }
}

// =====================================================================
// V2 patch: review finding characterization 
// A. Reentrancy: CEI seals same-function reentry only. Cross-function
//    reentry (beneficiary==owner callback revoke, owner callback
//    release) is NOT sealed; amounts still conserve because revoke
//    writes frozenVested/revoked BEFORE transferring (freeze-first).
//    A pre-debit hook (hook fires before balances move, cf. ERC777
//    tokensToSend ordering) observes new `released` with old balance:
//    inner revoke computes reclaim on the stale balance, double-counts
//    the in-flight amount, and the outer debit underflows -> whole tx
//    reverts, state unchanged. Post-credit hook (tokensReceived
//    ordering) observes consistent state and cross-function reentry
//    succeeds atomically.
// B. Cliff ordering: mainstream is cliff-first + constructor rejects
//    cliffDuration > duration (TokenVesting v2.5.1, VestingWalletCliff
//    v5.2.0; OZ VestingWallet has no cliff at all). V1 fixture allowed
//    cliff>duration and pinned the 0->total jump: that is fixture
//    behavior, NOT OZ-legal behavior. End-first ordering differs on
//    the set [start+duration, cliff): end-first vests total there,
//    cliff-first vests 0; revoke inside the set freezes total vs 0,
//    a permanent difference. StrictCliffVestingV2 is the mainstream
//    guard; EndFirstVestingV2 exists only to pin the difference set.
// C. Dust: 0<=d<=n-1 tight (n equal shares, F=k*n-1 attains d=n-1,
//    partial releases do not change it). Dust is NOT permanently
//    locked: revoke sweeps it to owner. It is stranded only when
//    never revoked and no sweep path exists.
// D. Underfunding: B<total can double-revert (release balance
//    shortfall, revoke reclaim underflow) until topped up; criterion
//    is B >= vested-released, not B >= total. Ordinary ERC20 top-up
//    unblocks; not necessarily permanent. Minimal fix:
//    fundAndActivate() pulls total atomically and verifies received
//    delta >= total before activation (catches fee-on-transfer).
//    Conservation with shortfall/donations:
//      released + reclaimed + balance = total + donations - shortfall
//    where shortfall = total - initially funded.
// =====================================================================

interface IHookReceiverV2 {
    function onHook(address from, uint256 amount) external;
}

/// @notice ERC777-like hook token. PreDebit fires the recipient hook
/// before balances move (stale-balance observation); PostCredit fires
/// after balances move (consistent observation).
contract HookTokenV2 is MockERC20V2 {
    enum HookPoint {
        None,
        PreDebit,
        PostCredit
    }

    HookPoint public hookPoint;
    address public hookTarget;

    constructor() MockERC20V2("HOOK") {}

    function setHook(HookPoint p, address target) external {
        hookPoint = p;
        hookTarget = target;
    }

    function transfer(address to, uint256 amount) public override returns (bool) {
        if (hookPoint == HookPoint.PreDebit && to == hookTarget) {
            IHookReceiverV2(to).onHook(msg.sender, amount);
        }
        bool ok = super.transfer(to, amount);
        if (hookPoint == HookPoint.PostCredit && to == hookTarget) {
            IHookReceiverV2(to).onHook(msg.sender, amount);
        }
        return ok;
    }
}

/// @notice Fee-on-transfer token: recipient receives 90%.
contract FeeTokenV2 is MockERC20V2 {
    constructor() MockERC20V2("FEE") {}

    function transferFrom(address from, address to, uint256 amount) public override returns (bool) {
        bool ok = super.transferFrom(from, to, amount);
        uint256 fee = amount / 10;
        balanceOf[to] -= fee;
        totalSupply -= fee;
        return ok;
    }
}

contract ReentrantActorV2 is IHookReceiverV2 {
    enum Action {
        None,
        Revoke,
        Release
    }

    LinearVestingV2 public vesting;
    Action public action;
    bool public armed;
    bool public catchErrors;
    uint256 public hookCalls;
    uint256 public observedReleased;
    uint256 public observedBalance;
    bool public observedRevoked;
    bool public innerReverted;

    function arm(LinearVestingV2 vesting_, Action action_, bool catch_) external {
        vesting = vesting_;
        action = action_;
        catchErrors = catch_;
        armed = true;
    }

    function onHook(address, uint256) external override {
        if (!armed) return;
        armed = false; // one-shot: no recursive hook storms
        hookCalls++;
        observedReleased = vesting.released();
        observedBalance = vesting.token().balanceOf(address(vesting));
        observedRevoked = vesting.revoked();
        if (action == Action.Revoke) {
            if (catchErrors) {
                try vesting.revoke() returns (uint256) {}
                catch {
                    innerReverted = true;
                }
            } else {
                vesting.revoke();
            }
        } else if (action == Action.Release) {
            if (catchErrors) {
                try vesting.release() returns (uint256) {}
                catch {
                    innerReverted = true;
                }
            } else {
                vesting.release();
            }
        }
    }

    function callRelease() external returns (uint256) {
        return vesting.release();
    }

    function callRevoke() external returns (uint256) {
        return vesting.revoke();
    }
}

/// @notice Mainstream guard: constructor rejects cliffDuration>duration.
contract StrictCliffVestingV2 is LinearVestingV2 {
    constructor(
        MockERC20V2 token_,
        address owner_,
        address beneficiary_,
        uint256 total_,
        uint256 start_,
        uint256 cliffDuration,
        uint256 duration_,
        bool revocable_
    ) LinearVestingV2(token_, owner_, beneficiary_, total_, start_, cliffDuration, duration_, revocable_) {
        require(cliffDuration <= duration_, "cliff>duration");
    }
}

/// @notice End-first ordering variant, ONLY to pin the difference set
/// [start+duration, cliff). Not mainstream; do not ship.
contract EndFirstVestingV2 is LinearVestingV2 {
    constructor(
        MockERC20V2 token_,
        address owner_,
        address beneficiary_,
        uint256 total_,
        uint256 start_,
        uint256 cliffDuration,
        uint256 duration_,
        bool revocable_
    ) LinearVestingV2(token_, owner_, beneficiary_, total_, start_, cliffDuration, duration_, revocable_) {}

    function vestedAmount(uint256 t) public view override returns (uint256) {
        if (revoked) return frozenVested;
        if (t >= start + duration) return total; // end first
        if (t < cliff) return 0;
        if (t <= start) return 0;
        return (total * (t - start)) / duration;
    }
}

/// @notice Minimal underfunding fix: one-shot atomic funding verified
/// by balance delta; release/revoke gated on activation.
contract FundAndActivateVestingV2 is LinearVestingV2 {
    bool public activated;

    constructor(
        MockERC20V2 token_,
        address owner_,
        address beneficiary_,
        uint256 total_,
        uint256 start_,
        uint256 cliffDuration,
        uint256 duration_,
        bool revocable_
    ) LinearVestingV2(token_, owner_, beneficiary_, total_, start_, cliffDuration, duration_, revocable_) {}

    function fundAndActivate() external {
        require(!activated, "already activated");
        uint256 before = token.balanceOf(address(this));
        require(token.transferFrom(msg.sender, address(this), total), "pull failed");
        require(token.balanceOf(address(this)) - before >= total, "shortfall");
        activated = true;
    }

    function release() public override returns (uint256) {
        require(activated, "not activated");
        return super.release();
    }

    function revoke() public override returns (uint256) {
        require(activated, "not activated");
        return super.revoke();
    }
}

contract VestingV2PatchTest is Test {
    uint256 internal constant START = 1_700_000_000;
    address internal owner = address(0xA11CE);
    address internal beneficiary = address(0xB0B);

    /// @dev total=1000, cliff 0, duration 100: warp START+50 => vested 500.
    function _hookVesting(address owner_, address beneficiary_) internal returns (LinearVestingV2 v, HookTokenV2 t) {
        t = new HookTokenV2();
        v = new LinearVestingV2(t, owner_, beneficiary_, 1000, START, 0, 100, true);
        t.mint(address(v), 1000);
        vm.warp(START + 50);
    }

    // ---------- A. reentrancy characterization ----------

    function test_reenterReleaseSealedByCEI() public {
        ReentrantActorV2 actor = new ReentrantActorV2();
        (LinearVestingV2 v, HookTokenV2 t) = _hookVesting(owner, address(actor));
        t.setHook(HookTokenV2.HookPoint.PostCredit, address(actor));
        actor.arm(v, ReentrantActorV2.Action.Release, true);
        assertEq(actor.callRelease(), 500, "outer pays vested");
        assertEq(actor.hookCalls(), 1);
        assertEq(actor.observedReleased(), 500, "CEI: released written before transfer");
        assertEq(t.balanceOf(address(actor)), 500, "inner release paid exactly 0");
        assertEq(v.released(), 500);
    }

    function test_beneficiaryOwnerCallbackRevokeNotSealed() public {
        ReentrantActorV2 actor = new ReentrantActorV2();
        (LinearVestingV2 v, HookTokenV2 t) = _hookVesting(address(actor), address(actor));
        t.setHook(HookTokenV2.HookPoint.PostCredit, address(actor));
        actor.arm(v, ReentrantActorV2.Action.Revoke, false);
        // Third-party-triggered release atomically freezes via callback:
        // CEI does not seal cross-function revoke. Amounts conserve.
        assertEq(actor.callRelease(), 500);
        assertTrue(v.revoked(), "callback revoke froze schedule");
        assertEq(v.frozenVested(), 500);
        assertEq(t.balanceOf(address(actor)), 1000, "500 vested + 500 reclaimed");
        assertEq(t.balanceOf(address(v)), 0);
    }

    function test_revokeFreezeWrittenBeforeTransferCallbackRelease() public {
        ReentrantActorV2 actor = new ReentrantActorV2();
        (LinearVestingV2 v, HookTokenV2 t) = _hookVesting(address(actor), address(actor));
        t.setHook(HookTokenV2.HookPoint.PostCredit, address(actor));
        actor.arm(v, ReentrantActorV2.Action.Release, true);
        assertEq(actor.callRevoke(), 500, "reclaim unvested half");
        assertTrue(actor.observedRevoked(), "freeze state written before transfer");
        assertEq(actor.observedReleased(), 0, "release not yet done at hook");
        assertEq(t.balanceOf(address(actor)), 1000, "500 reclaim + 500 callback release");
        assertEq(v.released(), 500);
    }

    function test_doubleRevokeCallbackNoCatchRevertsWhole() public {
        ReentrantActorV2 actor = new ReentrantActorV2();
        (LinearVestingV2 v, HookTokenV2 t) = _hookVesting(address(actor), address(actor));
        t.setHook(HookTokenV2.HookPoint.PostCredit, address(actor));
        actor.arm(v, ReentrantActorV2.Action.Revoke, false);
        vm.expectRevert(bytes("already revoked"));
        actor.callRevoke();
        // Freeze-first makes the inner revoke revert; uncaught, the
        // whole outer revoke rolls back.
        assertFalse(v.revoked(), "rolled back");
        assertEq(t.balanceOf(address(v)), 1000, "balance untouched");
        // With catch, outer succeeds and inner revert is observable.
        actor.arm(v, ReentrantActorV2.Action.Revoke, true);
        assertEq(actor.callRevoke(), 500);
        assertTrue(actor.innerReverted(), "inner double-revoke reverted");
        assertTrue(v.revoked());
    }

    function test_ownerCallbackReleasePaysBeneficiary() public {
        ReentrantActorV2 actor = new ReentrantActorV2();
        (LinearVestingV2 v, HookTokenV2 t) = _hookVesting(address(actor), beneficiary);
        t.setHook(HookTokenV2.HookPoint.PostCredit, address(actor));
        actor.arm(v, ReentrantActorV2.Action.Release, false);
        assertEq(actor.callRevoke(), 500);
        assertEq(t.balanceOf(beneficiary), 500, "callback release paid beneficiary");
        assertEq(t.balanceOf(address(actor)), 500, "owner reclaim");
        assertEq(t.balanceOf(address(v)), 0, "conservation");
    }

    function test_preDebitHookStaleBalanceDoubleCountReverts() public {
        ReentrantActorV2 actor = new ReentrantActorV2();
        (LinearVestingV2 v, HookTokenV2 t) = _hookVesting(address(actor), address(actor));
        t.setHook(HookTokenV2.HookPoint.PreDebit, address(actor));
        actor.arm(v, ReentrantActorV2.Action.Revoke, false);
        // Hook sees released=500 (new) with balance=1000 (old): inner
        // reclaim = 1000 - (500-500) = 1000 sweeps everything, then the
        // outer 500 debit underflows. Whole tx reverts.
        vm.expectRevert();
        actor.callRelease();
        assertEq(v.released(), 0, "rolled back");
        assertFalse(v.revoked(), "rolled back");
        assertEq(t.balanceOf(address(v)), 1000);
        assertEq(t.balanceOf(address(actor)), 0);
    }

    // ---------- B. cliff ordering ----------

    function test_strictCliffRejectsBeyondDuration() public {
        MockERC20V2 t = new MockERC20V2("V");
        vm.expectRevert(bytes("cliff>duration"));
        new StrictCliffVestingV2(t, owner, beneficiary, 1000, START, 800 days, 720 days, true);
        // Equal is mainstream-legal.
        StrictCliffVestingV2 ok = new StrictCliffVestingV2(t, owner, beneficiary, 1000, START, 720 days, 720 days, true);
        assertEq(ok.vestedAmount(START + 720 days - 1), 0);
        assertEq(ok.vestedAmount(START + 720 days), 1000);
    }

    function test_cliffOrderingDifferenceSet() public {
        MockERC20V2 t = new MockERC20V2("V");
        LinearVestingV2 cliffFirst = new LinearVestingV2(t, owner, beneficiary, 1000, START, 800 days, 720 days, true);
        EndFirstVestingV2 endFirst = new EndFirstVestingV2(t, owner, beneficiary, 1000, START, 800 days, 720 days, true);
        // Difference set [START+720d, START+800d): 0 vs total.
        assertEq(cliffFirst.vestedAmount(START + 720 days), 0, "cliff-first at end");
        assertEq(endFirst.vestedAmount(START + 720 days), 1000, "end-first at end");
        assertEq(cliffFirst.vestedAmount(START + 800 days - 1), 0);
        assertEq(endFirst.vestedAmount(START + 800 days - 1), 1000);
        assertEq(cliffFirst.vestedAmount(START + 800 days), 1000, "agree at cliff");
        assertEq(endFirst.vestedAmount(START + 800 days), 1000);
        assertEq(cliffFirst.vestedAmount(START + 719 days), 0, "agree before end");
        assertEq(endFirst.vestedAmount(START + 719 days), 0);
    }

    function test_cliffOrderingRevokeInDifferenceSetPermanent() public {
        MockERC20V2 t1 = new MockERC20V2("V");
        LinearVestingV2 cliffFirst = new LinearVestingV2(t1, owner, beneficiary, 1000, START, 800 days, 720 days, true);
        t1.mint(address(cliffFirst), 1000);
        MockERC20V2 t2 = new MockERC20V2("V");
        EndFirstVestingV2 endFirst =
            new EndFirstVestingV2(t2, owner, beneficiary, 1000, START, 800 days, 720 days, true);
        t2.mint(address(endFirst), 1000);
        vm.warp(START + 750 days); // inside [S+D, C)
        vm.prank(owner);
        assertEq(cliffFirst.revoke(), 1000, "cliff-first: owner reclaims all");
        assertEq(cliffFirst.frozenVested(), 0, "beneficiary frozen at 0 forever");
        vm.prank(owner);
        assertEq(endFirst.revoke(), 0, "end-first: nothing to reclaim");
        assertEq(endFirst.frozenVested(), 1000, "beneficiary frozen at total");
    }

    // ---------- C. dust tightness / wording ----------

    function _multiEqual(uint256 total_, uint256 n)
        internal
        returns (MultiVestingV2 m, MockERC20V2 t, address[] memory users)
    {
        t = new MockERC20V2("M");
        users = new address[](n);
        uint256[] memory s = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            users[i] = address(uint160(0x2000 + i));
            s[i] = 1;
        }
        m = new MultiVestingV2(t, owner, total_, START, 0, 100, users, s);
        t.mint(address(m), total_);
    }

    function test_dustTightKnMinus1() public {
        // n=4, k=25, F=99: each floor(99/4)=24, dust=3=n-1 (tight).
        (MultiVestingV2 m, MockERC20V2 t, address[] memory users) = _multiEqual(99, 4);
        vm.warp(START + 100);
        for (uint256 i = 0; i < 4; i++) {
            assertEq(m.release(users[i]), 24);
        }
        assertEq(t.balanceOf(address(m)), 3, "dust = n-1 exactly");
        // No user path to dust absent revoke: stranded, not locked-by-math.
        for (uint256 i = 0; i < 4; i++) {
            assertEq(m.release(users[i]), 0);
        }
        assertEq(t.balanceOf(address(m)), 3, "stranded absent revoke");
        // Revoke sweeps dust to owner: not permanently locked.
        vm.prank(owner);
        assertEq(m.revoke(), 3, "dust to owner on revoke");
        assertEq(t.balanceOf(owner), 3);
    }

    function test_dustPartialReleaseUnchanged() public {
        (MultiVestingV2 m, MockERC20V2 t, address[] memory users) = _multiEqual(99, 4);
        vm.warp(START + 50); // vestedTotal = floor(99/2) = 49
        for (uint256 i = 0; i < 4; i++) {
            assertEq(m.release(users[i]), 12, "floor(49/4)");
        }
        vm.warp(START + 100);
        for (uint256 i = 0; i < 4; i++) {
            assertEq(m.release(users[i]), 12, "telescopes to 24");
        }
        assertEq(t.balanceOf(address(m)), 3, "same dust n-1");
    }

    function testFuzz_dustTightEqualShares(uint256 n_, uint256 k_) public {
        uint256 n = bound(n_, 2, 16);
        uint256 k = bound(k_, 1, 1e18);
        uint256 total_ = k * n - 1; // F = k*n - 1 attains dust n-1
        (MultiVestingV2 m, MockERC20V2 t, address[] memory users) = _multiEqual(total_, n);
        vm.warp(START + 100);
        uint256 paid;
        for (uint256 i = 0; i < n; i++) {
            assertEq(m.release(users[i]), k - 1, "floor((kn-1)/n)=k-1");
            paid += k - 1;
        }
        assertEq(total_ - paid, n - 1, "dust tight");
        assertEq(t.balanceOf(address(m)), n - 1);
    }

    // ---------- D. underfunding ----------

    function _underfunded(uint256 funded) internal returns (LinearVestingV2 v, MockERC20V2 t) {
        t = new MockERC20V2("V");
        v = new LinearVestingV2(t, owner, beneficiary, 100, START, 0, 100, true);
        t.mint(address(v), funded);
        vm.warp(START + 60); // vested = 60
    }

    function test_underfundedDoubleRevert() public {
        (LinearVestingV2 v, MockERC20V2 t) = _underfunded(50);
        assertEq(v.vestedAmount(block.timestamp), 60);
        vm.expectRevert(); // release: transfer 60 > balance 50
        v.release();
        vm.prank(owner);
        vm.expectRevert(); // revoke: reclaim 50-(60-0) underflows
        v.revoke();
        // Conservation: R + reclaimed + B = total + donations - shortfall
        assertEq(v.released() + v.reclaimed() + t.balanceOf(address(v)), 100 + 0 - 50);
        // Ordinary ERC20 top-up unblocks: not necessarily permanent.
        t.mint(address(v), 50);
        assertEq(v.release(), 60, "release works after top-up");
    }

    function test_underfundedCriterionBalanceVsOwed() public {
        // B=60 < total=100 but B >= vested-released=60: release works.
        (LinearVestingV2 v,) = _underfunded(60);
        assertEq(v.release(), 60, "criterion B>=V-R, not B>=total");
        // B=59: one wei short reverts.
        (LinearVestingV2 v2,) = _underfunded(59);
        vm.expectRevert();
        v2.release();
    }

    function test_conservationDonationsShortfall() public {
        (LinearVestingV2 v, MockERC20V2 t) = _underfunded(50);
        t.mint(address(v), 10); // donation
        // R + reclaimed + B = 60 = total 100 + donations 10 - shortfall 50
        assertEq(v.released() + v.reclaimed() + t.balanceOf(address(v)), 100 + 10 - 50);
        assertEq(v.release(), 60, "donation covers owed exactly");
        assertEq(v.released() + v.reclaimed() + t.balanceOf(address(v)), 100 + 10 - 50, "identity holds");
    }

    function test_fundAndActivateGatesAndVerifies() public {
        MockERC20V2 t = new MockERC20V2("V");
        FundAndActivateVestingV2 v = new FundAndActivateVestingV2(t, owner, beneficiary, 100, START, 0, 100, true);
        vm.warp(START + 60);
        vm.expectRevert(bytes("not activated"));
        v.release();
        vm.prank(owner);
        vm.expectRevert(bytes("not activated"));
        v.revoke();
        // Insufficient balance: pull reverts, stays unactivated.
        t.mint(owner, 50);
        vm.startPrank(owner);
        t.approve(address(v), 100);
        vm.expectRevert();
        v.fundAndActivate();
        vm.stopPrank();
        assertFalse(v.activated());
        // Full funding activates exactly once.
        t.mint(owner, 50);
        vm.prank(owner);
        v.fundAndActivate();
        assertTrue(v.activated());
        assertEq(t.balanceOf(address(v)), 100);
        vm.prank(owner);
        vm.expectRevert(bytes("already activated"));
        v.fundAndActivate();
        assertEq(v.release(), 60, "schedule live after activation");
    }

    function test_fundAndActivateCatchesFeeShortfall() public {
        FeeTokenV2 t = new FeeTokenV2();
        FundAndActivateVestingV2 v = new FundAndActivateVestingV2(t, owner, beneficiary, 100, START, 0, 100, true);
        t.mint(owner, 100);
        vm.startPrank(owner);
        t.approve(address(v), 100);
        vm.expectRevert(bytes("shortfall")); // received 90 < total 100
        v.fundAndActivate();
        vm.stopPrank();
        assertFalse(v.activated(), "fee shortfall blocks activation");
        assertEq(t.balanceOf(address(v)), 0, "pull rolled back");
        assertEq(t.balanceOf(owner), 100, "owner funds intact");
    }
}
