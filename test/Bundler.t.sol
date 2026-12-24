// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @notice ERC-4337 bundler entity-reputation ledger, V2.
/// V2 additions after adversarial review (every number
/// re-derived and re-verified locally; one formula
/// transcription in circulation was partly garbled, so the
/// garbled forms are pinned as rejected readings, not used):
/// (A) Slack after division. Production status (denominator
///     10, throttlingSlack 10, banSlack 50, slack added AFTER
///     dividing seen) is
///       banned    iff seen/10 > included + 50
///       throttled iff seen/10 > included + 10
///     i.e. exactly, multiplying through by 10 (strictness
///     preserved): banned iff seen > 10*included + 500,
///     throttled iff seen > 10*included + 100. V1's fixture
///     applied the same constants pre-division as a linear
///     form, seen > 10*included + 50 / + 10, so the fixture
///     bans 450 seen-ops earlier and throttles 90 earlier at
///     EVERY included count (slope identical: one included
///     op buys ten seen of headroom in both; only the
///     intercept differs, by exactly 10x the slack). At
///     included = 0: seen 11..50 fixture-throttled vs
///     production-OK, 51..100 fixture-BANNED vs production-
///     OK, 101..500 fixture-BANNED vs production-throttled,
///     first production ban at seen = 501, not 51. Two
///     rejected readings are pinned: integer floor division
///     (seen/10 floored) throttles first at 110 and bans
///     first at 510, diverging from the exact-rational form
///     on seen 101..109 and 501..509 at included = 0; and
///     the literally transcribed seen/(included+1) form,
///     which bans (200, 1) where production only throttles
///     (first ban at seen 101 vs production 511) -- the
///     denominator is the constant inclusion-rate
///     denominator, not a function of included.
/// (B) Decay does not preserve the ratio. Synchronous floor
///     halving sends (seen, included) = (10, 1) to (5, 0):
///     inclusion rate 10% -> 0, margin seen - 10*included
///     0 -> +5 (worse after decay), fixture throttle buffer
///     10 -> 5. Included credit is wiped in one period
///     while seen needs four: (10,1)->(5,0)->(2,0)->(1,0)
///     ->(0,0). Exact identity, with d = seen-10*included:
///     2*d' = d - (seen mod 2) + 10*(included mod 2), so an
///     odd included count is the destructive case. What
///     decay does preserve is the tier: d <= T implies
///     d' <= (T+10)/2, so for every threshold in play
///     (fixture 10/50, production 100/500) one decay step
///     never worsens the status tier, it only destroys
///     ratio/margin inside the tier. V1's "decay preserves
///     the ratio but grows the relative slack" is false in
///     its first clause.
/// (C) opsIncluded is a local intersection. Production
///     counting is opsIncluded = |S intersect I| where S is
///     the set of ops THIS node counted as seen: an op
///     included on chain that this node never saw credits
///     neither seen nor included (no backfill), so a banned
///     entity cannot be rehabilitated by other bundlers'
///     inclusions of ops outside S, and the same chain
///     event moves one node's ledger and not another's
///     (Rep_A != Rep_B from identical chain history).
///     Recovery through S is exact: from production-banned
///     (501, 0), observing k already-seen ops included
///     leaves seen at 501 and exits ban at k = 1 (501, 1)
///     and throttling at k = 41 (501, 41); k = 40 is still
///     throttled (501 > 500). V1's unconditional external
///     credit (seen+1 and included+1 for any external op)
///     is the false form. Counters are not the sets: decay
///     and seen-refunds move the counters below |S| and
///     |S intersect I| permanently -- re-observing an
///     already-counted op after decay does not restore the
///     decayed included credit.
/// (D) Stake is not an exemption. Status is stake-blind:
///     a staked entity at (501, 0) is BANNED, new ops are
///     rejected, its pending ops are purged, and staking
///     more after the ban rescues nothing; a staked
///     THROTTLED entity still has pending cap 1. Leniency
///     (modelled as admission of ops that need the staked
///     allowance) holds only for staked AND OK, and
///     requesting unstake drops it immediately while the
///     status itself does not move. Stake is still never
///     slashed: full withdrawal after the delay. V1's
///     "staked => always OK" is the largest production
///     deviation in the fixture. Purge-on-ban refunds no
///     seen: refunding the purged op would move (501, 0)
///     to throttled (500, 0) and readmission would
///     oscillate, so ban stability forces purge-no-refund
///     in this model. Purged ops stay in S, so if another
///     bundler does include one, the intersection credit
///     still lands.
/// (E) Seen can be refunded; the trigger set is the part
///     the transcription does not fix, so it is a policy
///     parameter with pinned consequences rather than an
///     invented rule text. Never (V1): replacement charges
///     seen again, 1 + n seen for 1 pending after n
///     replacements, drop-churn bans at 501. OnReplace:
///     replacement refunds the old op, seen stays 1 across
///     any number of replacements (the V1 double-charge is
///     not portable), but drop-churn still bans at 501.
///     OnDropOrReplace: drop also refunds, submit/drop
///     churn can never accumulate seen at all (seen returns
///     to 0 after every drop). Expiry never refunds under
///     any policy (congested legitimate ops still pay), and
///     purge never refunds (see D). Refund makes included
///     exceed the current seen counter possible while
///     staying bounded by |S|: replace A with B (seen 1,
///     |S| 2), observe both included: included 2 > seen 1.
///     Refund saturates at zero: decay can halve the seen
///     counter below the pending count (one pending op,
///     seen 1 -> 0), and a naive refund would underflow;
///     the saturated form replaces to seen 1, |S| 2.
/// @dev SIMPLIFIED MODEL -- one entity per op (paymaster /
///      factory abstracted to a single reputation entity),
///      unique op ids, no sender nonce / fee / bundle
///      mechanics (V1 covers those; this file pins the
///      reputation-ledger corrections). Admission status is
///      the production form; the fixture form is exposed
///      for comparison. MIN_STAKE / delays are model
///      parameters, not chain configuration.
contract BundlerRepV2 {
    uint256 public constant DENOM = 10;
    uint256 public constant THROTTLE_SLACK = 10;
    uint256 public constant BAN_SLACK = 50;
    uint256 public constant MIN_STAKE = 1 ether;
    uint256 public constant DECAY_PERIOD = 1 hours;
    uint256 public constant UNSTAKE_DELAY = 1 days;

    enum Status {
        OK,
        THROTTLED,
        BANNED
    }

    enum RefundPolicy {
        Never,
        OnReplace,
        OnDropOrReplace
    }

    struct Entity {
        uint256 seen; // counter: refundable, decayable
        uint256 included; // counter: decayable
        uint256 seenEver; // |S|
        uint256 includedEver; // |S intersect I| ever counted
        uint256 stake;
        uint256 pendingUnstake;
        uint256 unstakeReadyAt;
        uint256 lastDecay;
        bool init;
    }

    struct Op {
        address entity;
        uint256 validUntil;
        uint256 pendingIdx;
        bool pending;
        bool seenCounted;
        bool includedCounted;
        bool needsLeniency;
    }

    address public immutable bundler;
    RefundPolicy public immutable refundPolicy;

    mapping(address => Entity) public entities;
    mapping(bytes32 => Op) public ops;
    mapping(address => bytes32[]) internal _pendingList;

    event Submitted(bytes32 indexed id, address indexed entity);
    event Replaced(bytes32 indexed oldId, bytes32 indexed newId, address indexed entity);
    event Dropped(bytes32 indexed id);
    event Pruned(bytes32 indexed id);
    event Purged(address indexed entity, uint256 count);
    event IncludedObserved(bytes32 indexed id, address indexed entity);

    constructor(address bundler_, RefundPolicy refundPolicy_) {
        bundler = bundler_;
        refundPolicy = refundPolicy_;
    }

    // ---- pure reputation math --------------------------------

    /// @notice V1 fixture: slack pre-division, linear form.
    function statusFixture(uint256 seen, uint256 included) public pure returns (Status) {
        if (seen > included * DENOM + BAN_SLACK) return Status.BANNED;
        if (seen > included * DENOM + THROTTLE_SLACK) return Status.THROTTLED;
        return Status.OK;
    }

    /// @notice Production: slack after division, exact rational
    ///         form seen/10 > included + slack, multiplied
    ///         through by DENOM.
    function statusProd(uint256 seen, uint256 included) public pure returns (Status) {
        if (seen > (included + BAN_SLACK) * DENOM) return Status.BANNED;
        if (seen > (included + THROTTLE_SLACK) * DENOM) return Status.THROTTLED;
        return Status.OK;
    }

    /// @notice Rejected reading: integer floor division first.
    function statusProdFloorDiv(uint256 seen, uint256 included) public pure returns (Status) {
        if (seen / DENOM > included + BAN_SLACK) return Status.BANNED;
        if (seen / DENOM > included + THROTTLE_SLACK) return Status.THROTTLED;
        return Status.OK;
    }

    /// @notice Rejected reading: literally transcribed
    ///         seen/(included+1) against the slacks.
    function statusLiteralGarbled(uint256 seen, uint256 included) public pure returns (Status) {
        if (seen > BAN_SLACK * (included + 1)) return Status.BANNED;
        if (seen > THROTTLE_SLACK * (included + 1)) return Status.THROTTLED;
        return Status.OK;
    }

    function margin(uint256 seen, uint256 included) public pure returns (int256) {
        return int256(seen) - int256(included * DENOM);
    }

    function decayed(uint256 value, uint256 periods) public pure returns (uint256) {
        if (periods >= 256) return 0;
        return value >> periods;
    }

    function bufferFixtureToThrottle(uint256 seen, uint256 included) public pure returns (uint256) {
        uint256 cap = included * DENOM + THROTTLE_SLACK;
        return seen > cap ? 0 : cap - seen;
    }

    function bufferProdToThrottle(uint256 seen, uint256 included) public pure returns (uint256) {
        uint256 cap = (included + THROTTLE_SLACK) * DENOM;
        return seen > cap ? 0 : cap - seen;
    }

    function bufferProdToBan(uint256 seen, uint256 included) public pure returns (uint256) {
        uint256 cap = (included + BAN_SLACK) * DENOM;
        return seen > cap ? 0 : cap - seen;
    }

    // ---- entity views ----------------------------------------

    function statusOf(address e) public view returns (Status) {
        Entity storage en = entities[e];
        return statusProd(en.seen, en.included); // stake-blind
    }

    function statusFixtureOf(address e) public view returns (Status) {
        Entity storage en = entities[e];
        return statusFixture(en.seen, en.included);
    }

    function isStaked(address e) public view returns (bool) {
        return entities[e].stake >= MIN_STAKE;
    }

    /// @notice Leniency only for staked AND OK.
    function lenient(address e) public view returns (bool) {
        return isStaked(e) && statusOf(e) == Status.OK;
    }

    function pendingCount(address e) public view returns (uint256) {
        return _pendingList[e].length;
    }

    function _entity(address e) internal returns (Entity storage en) {
        en = entities[e];
        if (!en.init) {
            en.init = true;
            en.lastDecay = block.timestamp;
        }
    }

    // ---- stake (never slashed, never an exemption) -----------

    function stake() external payable {
        require(msg.value > 0, "zero stake");
        _entity(msg.sender).stake += msg.value;
    }

    function requestUnstake(uint256 amount) external {
        Entity storage en = _entity(msg.sender);
        require(amount > 0 && amount <= en.stake, "bad unstake");
        en.stake -= amount;
        en.pendingUnstake += amount;
        en.unstakeReadyAt = block.timestamp + UNSTAKE_DELAY;
    }

    function withdrawUnstake() external {
        Entity storage en = _entity(msg.sender);
        require(en.pendingUnstake > 0, "nothing unstaking");
        require(block.timestamp >= en.unstakeReadyAt, "unstake locked");
        uint256 amount = en.pendingUnstake;
        en.pendingUnstake = 0;
        (bool ok,) = msg.sender.call{value: amount}("");
        require(ok, "pay failed");
    }

    // ---- mempool ledger --------------------------------------

    function _checkAdmission(address e, bool needsLeniency, bool replacingSame) internal view {
        Status s = statusOf(e);
        require(s != Status.BANNED, "entity banned");
        if (s == Status.THROTTLED) {
            uint256 pending = _pendingList[e].length;
            if (replacingSame && pending > 0) pending -= 1;
            require(pending < 1, "entity throttled");
        }
        if (needsLeniency) require(lenient(e), "leniency requires staked OK");
    }

    function _addPending(bytes32 id, address e) internal {
        ops[id].pending = true;
        ops[id].pendingIdx = _pendingList[e].length;
        _pendingList[e].push(id);
    }

    function _removePending(bytes32 id) internal {
        Op storage op = ops[id];
        address e = op.entity;
        uint256 idx = op.pendingIdx;
        uint256 last = _pendingList[e].length - 1;
        if (idx != last) {
            bytes32 moved = _pendingList[e][last];
            _pendingList[e][idx] = moved;
            ops[moved].pendingIdx = idx;
        }
        _pendingList[e].pop();
        op.pending = false;
    }

    /// @notice Remove every pending op of a banned entity.
    ///         No seen refund (ban stability, see header D);
    ///         ops stay in S for intersection credit.
    function purgeBanned(address e) public returns (uint256 count) {
        if (statusOf(e) != Status.BANNED) return 0;
        count = _pendingList[e].length;
        for (uint256 i = 0; i < count; i++) {
            ops[_pendingList[e][i]].pending = false;
        }
        delete _pendingList[e];
        if (count > 0) emit Purged(e, count);
    }

    function submit(bytes32 id, address e, bool needsLeniency, uint256 validUntil) external {
        require(e != address(0), "no entity");
        require(!ops[id].seenCounted, "op already seen");
        require(validUntil >= block.timestamp, "already expired");
        _checkAdmission(e, needsLeniency, false);
        Entity storage en = _entity(e);
        ops[id] = Op(e, validUntil, 0, false, true, false, needsLeniency);
        en.seen += 1;
        en.seenEver += 1;
        _addPending(id, e);
        emit Submitted(id, e);
        purgeBanned(e); // crossing into ban purges stock incl. this op
    }

    function replace(bytes32 oldId, bytes32 newId, bool needsLeniency, uint256 validUntil) external {
        Op storage old = ops[oldId];
        require(old.pending, "old not pending");
        require(!ops[newId].seenCounted, "op already seen");
        require(validUntil >= block.timestamp, "already expired");
        address e = old.entity;
        _checkAdmission(e, needsLeniency, true);
        _removePending(oldId);
        Entity storage en = _entity(e);
        // refund saturates at zero: decay may already have
        // halved the seen counter below the pending count
        if (refundPolicy != RefundPolicy.Never && en.seen > 0) en.seen -= 1;
        ops[newId] = Op(e, validUntil, 0, false, true, false, needsLeniency);
        en.seen += 1;
        en.seenEver += 1;
        _addPending(newId, e);
        emit Replaced(oldId, newId, e);
        purgeBanned(e);
    }

    function drop(bytes32 id) external {
        require(msg.sender == bundler, "only bundler");
        require(ops[id].pending, "not pending");
        address e = ops[id].entity;
        _removePending(id);
        if (refundPolicy == RefundPolicy.OnDropOrReplace && entities[e].seen > 0) entities[e].seen -= 1;
        emit Dropped(id);
    }

    /// @notice Expiry never refunds seen, under any policy.
    function pruneExpired(bytes32 id) external {
        require(ops[id].pending, "not pending");
        require(block.timestamp > ops[id].validUntil, "not expired");
        _removePending(id);
        emit Pruned(id);
    }

    /// @notice Local intersection credit: counts only ops this
    ///         node already counted as seen. An unseen external
    ///         inclusion changes nothing and backfills nothing.
    /// @return counted true iff this observation credited included.
    function observeIncluded(bytes32 id) external returns (bool counted) {
        Op storage op = ops[id];
        if (!op.seenCounted || op.includedCounted) return false;
        op.includedCounted = true;
        Entity storage en = entities[op.entity];
        en.included += 1;
        en.includedEver += 1;
        if (op.pending) _removePending(id);
        emit IncludedObserved(id, op.entity);
        return true;
    }

    /// @notice Hourly floor-halving of both counters. The sets
    ///         S and S-intersect-I (seenEver / includedEver)
    ///         do not decay; the counters fall below them.
    function decay(address e) external {
        Entity storage en = _entity(e);
        uint256 periods = (block.timestamp - en.lastDecay) / DECAY_PERIOD;
        require(periods > 0, "decay too soon");
        en.seen = decayed(en.seen, periods);
        en.included = decayed(en.included, periods);
        en.lastDecay += periods * DECAY_PERIOD;
    }
}

/// @notice Handler with ghost mirror, OnReplace policy.
contract BundlerRepV2Handler is Test {
    BundlerRepV2 public mp;
    address public bundler;
    address[2] public entities;

    struct GhostOp {
        bytes32 id;
        address entity;
        uint256 validUntil;
    }

    GhostOp[] public pending;
    bytes32[] public submitted;
    mapping(address => uint256) public gSeen;
    mapping(address => uint256) public gIncluded;
    mapping(address => uint256) public gSeenEver;
    mapping(address => uint256) public gIncludedEver;
    mapping(address => uint256) public gPending;
    mapping(address => uint256) public gStake;
    mapping(address => uint256) public gPendingUnstake;
    mapping(address => uint256) public gUnstakeReadyAt;
    mapping(address => uint256) public gLastDecay;
    mapping(address => bool) public gTouched;
    mapping(bytes32 => bool) public gCounted;
    mapping(bytes32 => address) public gOpEntity;
    uint256 public nextId = 1;
    uint256 public badSuccess;
    uint256 public badFailure;

    constructor(BundlerRepV2 mp_, address bundler_) {
        mp = mp_;
        bundler = bundler_;
        entities = [address(0xB1), address(0xB2)];
        for (uint256 i = 0; i < 2; i++) {
            vm.deal(entities[i], 100 ether);
            gLastDecay[entities[i]] = block.timestamp;
        }
    }

    function _touch(address e) internal {
        if (!gTouched[e]) {
            gTouched[e] = true;
            gLastDecay[e] = block.timestamp;
        }
    }

    function _admissible(address e, bool replacing) internal view returns (bool) {
        BundlerRepV2.Status s = mp.statusProd(gSeen[e], gIncluded[e]);
        if (s == BundlerRepV2.Status.BANNED) return false;
        if (s == BundlerRepV2.Status.THROTTLED) {
            uint256 p = gPending[e];
            if (replacing && p > 0) p -= 1;
            if (p >= 1) return false;
        }
        return true;
    }

    function _removePendingAt(uint256 idx) internal {
        gPending[pending[idx].entity] -= 1;
        pending[idx] = pending[pending.length - 1];
        pending.pop();
    }

    function _ghostPurge(address e) internal {
        if (mp.statusProd(gSeen[e], gIncluded[e]) != BundlerRepV2.Status.BANNED) return;
        uint256 i = 0;
        while (i < pending.length) {
            if (pending[i].entity == e) {
                _removePendingAt(i);
            } else {
                i++;
            }
        }
    }

    function submit(uint256 seed) external {
        address e = entities[seed % 2];
        bytes32 id = bytes32(nextId++);
        uint256 validUntil = block.timestamp + 1 days;
        bool expectOk = _admissible(e, false);
        try mp.submit(id, e, false, validUntil) {
            if (!expectOk) badSuccess++;
            _touch(e);
            submitted.push(id);
            gOpEntity[id] = e;
            gSeen[e] += 1;
            gSeenEver[e] += 1;
            pending.push(GhostOp(id, e, validUntil));
            gPending[e] += 1;
            _ghostPurge(e);
        } catch {
            if (expectOk) badFailure++;
        }
    }

    function drop(uint256 seed) external {
        if (pending.length == 0) return;
        uint256 idx = seed % pending.length;
        vm.prank(bundler);
        mp.drop(pending[idx].id); // OnReplace: no refund
        _removePendingAt(idx);
    }

    function replace(uint256 seed) external {
        if (pending.length == 0) return;
        uint256 idx = seed % pending.length;
        GhostOp memory old = pending[idx];
        bytes32 id = bytes32(nextId++);
        uint256 validUntil = block.timestamp + 1 days;
        bool expectOk = _admissible(old.entity, true);
        try mp.replace(old.id, id, false, validUntil) {
            if (!expectOk) badSuccess++;
            submitted.push(id);
            gOpEntity[id] = old.entity;
            gSeenEver[old.entity] += 1;
            // refund saturates at 0 (decay), then charge +1
            gSeen[old.entity] = (gSeen[old.entity] > 0 ? gSeen[old.entity] - 1 : 0) + 1;
            pending[idx] = GhostOp(id, old.entity, validUntil);
            _ghostPurge(old.entity);
        } catch {
            if (expectOk) badFailure++;
        }
    }

    function observe(uint256 seed) external {
        bytes32 id;
        bool known = submitted.length > 0 && seed % 4 != 0;
        if (known) {
            id = submitted[seed % submitted.length];
        } else {
            id = bytes32(uint256(0xF0000) + (seed % 1000)); // never submitted
        }
        bool expectCounted = known && !gCounted[id];
        bool counted = mp.observeIncluded(id);
        if (counted != expectCounted) badSuccess++;
        if (counted) {
            gCounted[id] = true;
            address e = gOpEntity[id];
            gIncluded[e] += 1;
            gIncludedEver[e] += 1;
            for (uint256 i = 0; i < pending.length; i++) {
                if (pending[i].id == id) {
                    _removePendingAt(i);
                    break;
                }
            }
        }
    }

    function prune(uint256 seed) external {
        if (pending.length == 0) return;
        uint256 idx = seed % pending.length;
        bool expectOk = block.timestamp > pending[idx].validUntil;
        try mp.pruneExpired(pending[idx].id) {
            if (!expectOk) badSuccess++;
            _removePendingAt(idx);
        } catch {
            if (expectOk) badFailure++;
        }
    }

    function warp(uint256 seed) external {
        vm.warp(block.timestamp + bound(seed, 1 minutes, 2 days));
    }

    function decay(uint256 seed) external {
        address e = entities[seed % 2];
        uint256 periods = gTouched[e] ? (block.timestamp - gLastDecay[e]) / 1 hours : 0;
        try mp.decay(e) {
            if (periods == 0) badSuccess++;
            gSeen[e] = mp.decayed(gSeen[e], periods);
            gIncluded[e] = mp.decayed(gIncluded[e], periods);
            gLastDecay[e] += periods * 1 hours;
        } catch {
            if (periods > 0) badFailure++;
        }
    }

    function stake(uint256 seed) external {
        address e = entities[seed % 2];
        uint256 amount = bound(seed, 0.5 ether, 1.5 ether);
        _touch(e);
        vm.prank(e);
        mp.stake{value: amount}();
        gStake[e] += amount;
    }

    function requestUnstake(uint256 seed) external {
        address e = entities[seed % 2];
        if (gStake[e] == 0) return;
        _touch(e);
        uint256 amount = bound(seed, 1, gStake[e]);
        vm.prank(e);
        mp.requestUnstake(amount);
        gStake[e] -= amount;
        gPendingUnstake[e] += amount;
        gUnstakeReadyAt[e] = block.timestamp + 1 days;
    }

    function withdrawUnstake(uint256 seed) external {
        address e = entities[seed % 2];
        bool expectOk = gPendingUnstake[e] > 0 && block.timestamp >= gUnstakeReadyAt[e];
        vm.prank(e);
        try mp.withdrawUnstake() {
            if (!expectOk) badSuccess++;
            gPendingUnstake[e] = 0;
        } catch {
            if (expectOk) badFailure++;
        }
    }
}

contract BundlerInvariantV2Test is StdInvariant, Test {
    BundlerRepV2 internal mp; // OnReplace
    BundlerRepV2Handler internal handler;
    address internal bundler = address(0xD1);
    address internal ent = address(0xB1);
    address internal ent2 = address(0xB2);
    uint256 internal _nextId = 1;

    function setUp() public {
        vm.warp(1_700_000_000);
        mp = new BundlerRepV2(bundler, BundlerRepV2.RefundPolicy.OnReplace);
        handler = new BundlerRepV2Handler(mp, bundler);
        targetContract(address(handler));
        vm.deal(ent, 100 ether);
        vm.deal(ent2, 100 ether);
        vm.deal(bundler, 10 ether);
    }

    function _id() internal returns (bytes32) {
        return bytes32(_nextId++);
    }

    function _submit(BundlerRepV2 ledger, address e) internal returns (bytes32 id) {
        id = _id();
        ledger.submit(id, e, false, block.timestamp + 7 days);
    }

    function _churnDrop(BundlerRepV2 ledger, address e, uint256 times) internal {
        for (uint256 i = 0; i < times; i++) {
            bytes32 id = _submit(ledger, e);
            vm.prank(bundler);
            ledger.drop(id);
        }
    }

    function _counters(BundlerRepV2 ledger, address e)
        internal
        view
        returns (uint256 seen, uint256 included, uint256 seenEver, uint256 includedEver)
    {
        (seen, included, seenEver, includedEver,,,,,) = ledger.entities(e);
    }

    // ---- invariants ------------------------------------------

    function invariant_ghostMirror() public view {
        uint256 held;
        for (uint256 i = 0; i < 2; i++) {
            address e = handler.entities(i);
            (uint256 seen, uint256 included, uint256 seenEver, uint256 includedEver, uint256 stakeAmt,
                uint256 pendUnstake,,,) = mp.entities(e);
            assertEq(seen, handler.gSeen(e));
            assertEq(included, handler.gIncluded(e));
            assertEq(seenEver, handler.gSeenEver(e));
            assertEq(includedEver, handler.gIncludedEver(e));
            assertEq(stakeAmt, handler.gStake(e));
            assertEq(pendUnstake, handler.gPendingUnstake(e));
            assertEq(mp.pendingCount(e), handler.gPending(e));
            // counters never exceed the sets they decay/refund from
            assertLe(seen, seenEver);
            assertLe(included, includedEver);
            assertLe(includedEver, seenEver);
            // status is stake-blind, leniency is staked-and-OK
            assertEq(uint256(mp.statusOf(e)), uint256(mp.statusProd(seen, included)));
            assertEq(mp.lenient(e), stakeAmt >= mp.MIN_STAKE() && mp.statusOf(e) == BundlerRepV2.Status.OK);
            held += stakeAmt + pendUnstake;
        }
        assertEq(address(mp).balance, held);
        assertEq(handler.badSuccess(), 0);
        assertEq(handler.badFailure(), 0);
    }

    // ---- (A) slack after division ----------------------------

    function test_prodVsFixtureThresholdsExact() public view {
        // included = 0 divergence ranges, exact boundaries
        assertEq(uint256(mp.statusFixture(10, 0)), uint256(BundlerRepV2.Status.OK));
        assertEq(uint256(mp.statusFixture(11, 0)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusProd(11, 0)), uint256(BundlerRepV2.Status.OK));
        assertEq(uint256(mp.statusFixture(50, 0)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusFixture(51, 0)), uint256(BundlerRepV2.Status.BANNED));
        assertEq(uint256(mp.statusProd(51, 0)), uint256(BundlerRepV2.Status.OK));
        assertEq(uint256(mp.statusProd(100, 0)), uint256(BundlerRepV2.Status.OK));
        assertEq(uint256(mp.statusProd(101, 0)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusProd(500, 0)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusProd(501, 0)), uint256(BundlerRepV2.Status.BANNED));
        // buffers at origin: fixture 10/50, production 100/500
        assertEq(mp.bufferFixtureToThrottle(0, 0), 10);
        assertEq(mp.bufferProdToThrottle(0, 0), 100);
        assertEq(mp.bufferProdToBan(0, 0), 500);
        // farmed (5,5): fixture throttle buffer 55, production 145/545
        assertEq(mp.bufferFixtureToThrottle(5, 5), 55);
        assertEq(mp.bufferProdToThrottle(5, 5), 145);
        assertEq(mp.bufferProdToBan(5, 5), 545);
    }

    function test_prodVsFixtureGapConstant() public view {
        // first throttle/ban seen at included = 1, 5, 100:
        // gaps are constantly 90 / 450, slope identical
        uint256[3] memory incs = [uint256(1), 5, 100];
        uint256[3] memory fixThr = [uint256(21), 61, 1011];
        uint256[3] memory prodThr = [uint256(111), 151, 1101];
        for (uint256 k = 0; k < 3; k++) {
            uint256 i = incs[k];
            assertEq(uint256(mp.statusFixture(fixThr[k] - 1, i)), uint256(BundlerRepV2.Status.OK));
            assertEq(uint256(mp.statusFixture(fixThr[k], i)), uint256(BundlerRepV2.Status.THROTTLED));
            assertEq(uint256(mp.statusProd(prodThr[k] - 1, i)), uint256(BundlerRepV2.Status.OK));
            assertEq(uint256(mp.statusProd(prodThr[k], i)), uint256(BundlerRepV2.Status.THROTTLED));
            assertEq(prodThr[k] - fixThr[k], 90);
            assertEq(uint256(mp.statusFixture(fixThr[k] + 39, i)), uint256(BundlerRepV2.Status.THROTTLED));
            assertEq(uint256(mp.statusFixture(fixThr[k] + 40, i)), uint256(BundlerRepV2.Status.BANNED));
            assertEq(uint256(mp.statusProd(prodThr[k] + 399, i)), uint256(BundlerRepV2.Status.THROTTLED));
            assertEq(uint256(mp.statusProd(prodThr[k] + 400, i)), uint256(BundlerRepV2.Status.BANNED));
        }
    }

    function test_floorDivVariantDiverges() public view {
        // exact-rational throttles at 101, floor-div at 110
        assertEq(uint256(mp.statusProd(109, 0)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusProdFloorDiv(109, 0)), uint256(BundlerRepV2.Status.OK));
        assertEq(uint256(mp.statusProdFloorDiv(110, 0)), uint256(BundlerRepV2.Status.THROTTLED));
        // exact-rational bans at 501, floor-div at 510
        assertEq(uint256(mp.statusProd(509, 0)), uint256(BundlerRepV2.Status.BANNED));
        assertEq(uint256(mp.statusProdFloorDiv(509, 0)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusProdFloorDiv(510, 0)), uint256(BundlerRepV2.Status.BANNED));
    }

    function test_garbledLiteralRejected() public view {
        // seen/(included+1) bans (200,1); production throttles.
        assertEq(uint256(mp.statusLiteralGarbled(200, 1)), uint256(BundlerRepV2.Status.BANNED));
        assertEq(uint256(mp.statusProd(200, 1)), uint256(BundlerRepV2.Status.THROTTLED));
        // first ban at included=1: garbled 101, production 511
        assertEq(uint256(mp.statusLiteralGarbled(101, 1)), uint256(BundlerRepV2.Status.BANNED));
        assertEq(uint256(mp.statusProd(510, 1)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusProd(511, 1)), uint256(BundlerRepV2.Status.BANNED));
    }

    // ---- (B) decay -------------------------------------------

    function test_decayCounterexample10_1() public {
        bytes32 first;
        for (uint256 i = 0; i < 10; i++) {
            bytes32 id = _submit(mp, ent);
            if (i == 0) first = id;
        }
        assertTrue(mp.observeIncluded(first));
        (uint256 seen, uint256 included,,) = _counters(mp, ent);
        assertEq(seen, 10);
        assertEq(included, 1);
        assertEq(included * 10, seen); // inclusion rate exactly 1/10
        assertEq(mp.margin(seen, included), 0);
        assertEq(mp.bufferFixtureToThrottle(seen, included), 10);
        assertEq(mp.bufferProdToThrottle(seen, included), 100);

        vm.warp(block.timestamp + 1 hours);
        mp.decay(ent);
        (seen, included,,) = _counters(mp, ent);
        assertEq(seen, 5);
        assertEq(included, 0); // rate 10% -> 0 in one period
        assertEq(mp.margin(seen, included), 5); // margin worse, not preserved
        assertEq(mp.bufferFixtureToThrottle(seen, included), 5);
        assertEq(mp.bufferProdToThrottle(seen, included), 95);
        // tier unchanged in both forms despite the destroyed ratio
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.OK));
        assertEq(uint256(mp.statusFixtureOf(ent)), uint256(BundlerRepV2.Status.OK));
    }

    function test_decaySequenceIncludedWipedFirst() public view {
        // (10,1)->(5,0)->(2,0)->(1,0)->(0,0): included gone in
        // 1 period, seen needs 4
        assertEq(mp.decayed(10, 1), 5);
        assertEq(mp.decayed(1, 1), 0);
        assertEq(mp.decayed(10, 2), 2);
        assertEq(mp.decayed(10, 3), 1);
        assertEq(mp.decayed(10, 4), 0);
    }

    // ---- (C) local intersection ------------------------------

    /// @dev Churn ent to production ban (501, 0), storing ids.
    function _banEnt() internal returns (bytes32[] memory ids) {
        ids = new bytes32[](501);
        for (uint256 i = 0; i < 500; i++) {
            ids[i] = _submit(mp, ent);
            vm.prank(bundler);
            mp.drop(ids[i]);
        }
        ids[500] = _submit(mp, ent); // seen 501: banned, op purged
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.BANNED));
        assertEq(mp.pendingCount(ent), 0);
    }

    function test_externalUnseenInclusionNotBackfilled() public {
        _banEnt();
        // inclusion of an op this node never saw: no credit at all
        assertFalse(mp.observeIncluded(bytes32(uint256(0xDEAD))));
        (uint256 seen, uint256 included, uint256 seenEver, uint256 includedEver) = _counters(mp, ent);
        assertEq(seen, 501);
        assertEq(included, 0);
        assertEq(seenEver, 501);
        assertEq(includedEver, 0);
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.BANNED));
        // V1's unconditional credit would have moved fixture
        // (51,0) banned -> (52,1) throttled; local counting
        // leaves (51,0) banned
        assertEq(uint256(mp.statusFixture(51, 0)), uint256(BundlerRepV2.Status.BANNED));
        assertEq(uint256(mp.statusFixture(52, 1)), uint256(BundlerRepV2.Status.THROTTLED));
    }

    function test_localSeenInclusionRecoveryExact() public {
        bytes32[] memory ids = _banEnt();
        // observing already-seen ops included elsewhere:
        // seen frozen at 501, included climbs, exact exits
        assertTrue(mp.observeIncluded(ids[0]));
        (uint256 seen, uint256 included,,) = _counters(mp, ent);
        assertEq(seen, 501);
        assertEq(included, 1);
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.THROTTLED)); // 501 <= 510
        for (uint256 i = 1; i < 40; i++) assertTrue(mp.observeIncluded(ids[i]));
        (seen, included,,) = _counters(mp, ent);
        assertEq(included, 40);
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.THROTTLED)); // 501 > 500
        assertTrue(mp.observeIncluded(ids[40]));
        (seen, included,,) = _counters(mp, ent);
        assertEq(seen, 501);
        assertEq(included, 41);
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.OK)); // 501 <= 510
    }

    function test_twoNodeDivergenceSameChainEvent() public {
        BundlerRepV2 nodeB = new BundlerRepV2(bundler, BundlerRepV2.RefundPolicy.OnReplace);
        bytes32 id = _id();
        mp.submit(id, ent, false, block.timestamp + 7 days); // only node A saw it
        assertTrue(mp.observeIncluded(id));
        assertFalse(nodeB.observeIncluded(id)); // same chain event, no local seen
        (uint256 seenA, uint256 inclA,,) = _counters(mp, ent);
        (uint256 seenB, uint256 inclB,,) = _counters(nodeB, ent);
        assertEq(seenA, 1);
        assertEq(inclA, 1);
        assertEq(seenB, 0);
        assertEq(inclB, 0);
    }

    function test_observeIdempotentDecayDestroysCreditNotSet() public {
        bytes32 a = _submit(mp, ent);
        bytes32 b = _submit(mp, ent);
        assertTrue(mp.observeIncluded(a));
        assertTrue(mp.observeIncluded(b));
        assertFalse(mp.observeIncluded(a)); // duplicate: no double credit
        (uint256 seen, uint256 included, uint256 seenEver, uint256 includedEver) = _counters(mp, ent);
        assertEq(seen, 2);
        assertEq(included, 2);
        vm.warp(block.timestamp + 1 hours);
        mp.decay(ent);
        (seen, included, seenEver, includedEver) = _counters(mp, ent);
        assertEq(seen, 1);
        assertEq(included, 1); // counter halved
        assertEq(seenEver, 2); // sets do not decay
        assertEq(includedEver, 2);
        assertFalse(mp.observeIncluded(a)); // decayed credit not restored
        (, included,,) = _counters(mp, ent);
        assertEq(included, 1);
    }

    // ---- (D) stake non-exemption -----------------------------

    function test_stakedBannedStillBannedAndPurged() public {
        vm.prank(ent);
        mp.stake{value: 5 ether}();
        assertTrue(mp.lenient(ent));
        _banEnt(); // churn crosses ban despite 5 ether staked
        assertTrue(mp.isStaked(ent));
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.BANNED));
        assertFalse(mp.lenient(ent));
        assertEq(mp.pendingCount(ent), 0); // stock purged at ban
        // new ops rejected, rejection free; more stake rescues nothing
        vm.expectRevert(bytes("entity banned"));
        mp.submit(_id(), ent, false, block.timestamp + 7 days);
        vm.prank(ent);
        mp.stake{value: 5 ether}();
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.BANNED));
        vm.expectRevert(bytes("entity banned"));
        mp.submit(_id(), ent, false, block.timestamp + 7 days);
        (uint256 seen,,,) = _counters(mp, ent);
        assertEq(seen, 501);
        // purge is idempotent and refunds nothing (ban stable)
        assertEq(mp.purgeBanned(ent), 0);
        (seen,,,) = _counters(mp, ent);
        assertEq(seen, 501);
        // stake never slashed: full 10 ether back after delay
        vm.prank(ent);
        mp.requestUnstake(10 ether);
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.BANNED));
        uint256 balBefore = ent.balance;
        vm.warp(block.timestamp + 1 days);
        vm.prank(ent);
        mp.withdrawUnstake();
        assertEq(ent.balance, balBefore + 10 ether);
    }

    function test_stakedThrottledCapOneLeniencyOnlyOkStaked() public {
        bytes32 plain = _submit(mp, ent);
        // unstaked OK: plain admitted, leniency op rejected
        vm.expectRevert(bytes("leniency requires staked OK"));
        mp.submit(_id(), ent, true, block.timestamp + 7 days);
        vm.prank(ent);
        mp.stake{value: 1 ether}();
        bytes32 lenientOp = _id();
        mp.submit(lenientOp, ent, true, block.timestamp + 7 days); // staked+OK
        vm.prank(bundler);
        mp.drop(plain);
        vm.prank(bundler);
        mp.drop(lenientOp);
        _churnDrop(mp, ent, 99); // seen 2 + 99 = 101: throttled, staked
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.THROTTLED));
        assertTrue(mp.isStaked(ent));
        assertFalse(mp.lenient(ent));
        // leniency gone while throttled, plain still admitted (cap 1)
        vm.expectRevert(bytes("leniency requires staked OK"));
        mp.submit(_id(), ent, true, block.timestamp + 7 days);
        bytes32 one = _submit(mp, ent); // seen 102, pending 1
        vm.expectRevert(bytes("entity throttled")); // cap 1 despite stake
        mp.submit(_id(), ent, false, block.timestamp + 7 days);
        vm.prank(bundler);
        mp.drop(one);
    }

    function test_unlockImmediatelyLosesLeniency() public {
        vm.prank(ent);
        mp.stake{value: 1 ether}();
        bytes32 a = _id();
        mp.submit(a, ent, true, block.timestamp + 7 days);
        vm.prank(ent);
        mp.requestUnstake(1 ether); // unlock: staked=false at once
        assertFalse(mp.isStaked(ent));
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.OK)); // status unmoved
        vm.expectRevert(bytes("leniency requires staked OK"));
        mp.submit(_id(), ent, true, block.timestamp + 7 days);
        _submit(mp, ent); // plain op still fine
        uint256 balBefore = ent.balance;
        vm.warp(block.timestamp + 1 days);
        vm.prank(ent);
        mp.withdrawUnstake();
        assertEq(ent.balance, balBefore + 1 ether);
    }

    function test_grandfatheredThrottledStockNotPurged() public {
        bytes32[] memory ids = new bytes32[](101);
        for (uint256 i = 0; i < 101; i++) ids[i] = _submit(mp, ent);
        // 101st admission crosses into throttling; stock stands
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(mp.pendingCount(ent), 101);
        vm.expectRevert(bytes("entity throttled"));
        mp.submit(_id(), ent, false, block.timestamp + 7 days);
        for (uint256 i = 0; i < 101; i++) assertTrue(mp.observeIncluded(ids[i]));
        (uint256 seen, uint256 included,,) = _counters(mp, ent);
        assertEq(seen, 101);
        assertEq(included, 101);
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.OK));
        assertEq(mp.pendingCount(ent), 0);
    }

    // ---- (E) seen refund policies ----------------------------

    function test_replaceRefundPoliciesExact() public {
        BundlerRepV2[3] memory ledgers = [
            new BundlerRepV2(bundler, BundlerRepV2.RefundPolicy.Never),
            new BundlerRepV2(bundler, BundlerRepV2.RefundPolicy.OnReplace),
            new BundlerRepV2(bundler, BundlerRepV2.RefundPolicy.OnDropOrReplace)
        ];
        bytes32[3] memory cur;
        for (uint256 k = 0; k < 3; k++) {
            cur[k] = _submit(ledgers[k], ent);
            for (uint256 i = 0; i < 10; i++) {
                bytes32 nxt = _id();
                ledgers[k].replace(cur[k], nxt, false, block.timestamp + 7 days);
                cur[k] = nxt;
            }
            assertEq(ledgers[k].pendingCount(ent), 1);
        }
        (uint256 seenNever,,,) = _counters(ledgers[0], ent);
        (uint256 seenOnReplace,,,) = _counters(ledgers[1], ent);
        (uint256 seenOnDrop,,,) = _counters(ledgers[2], ent);
        assertEq(seenNever, 11); // V1 double-charge: 1 + 10
        assertEq(seenOnReplace, 1); // refunded: net zero per replace
        assertEq(seenOnDrop, 1);
        // fixture would throttle the Never ledger, production not
        assertEq(uint256(ledgers[0].statusFixtureOf(ent)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(ledgers[0].statusOf(ent)), uint256(BundlerRepV2.Status.OK));
        // drop: refund only under OnDropOrReplace
        for (uint256 k = 0; k < 3; k++) {
            vm.prank(bundler);
            ledgers[k].drop(cur[k]);
        }
        (seenNever,,,) = _counters(ledgers[0], ent);
        (seenOnReplace,,,) = _counters(ledgers[1], ent);
        (seenOnDrop,,,) = _counters(ledgers[2], ent);
        assertEq(seenNever, 11);
        assertEq(seenOnReplace, 1);
        assertEq(seenOnDrop, 0);
        // expiry never refunds under any policy
        bytes32[3] memory exp;
        for (uint256 k = 0; k < 3; k++) {
            exp[k] = _id();
            ledgers[k].submit(exp[k], ent, false, block.timestamp + 1 hours);
        }
        vm.warp(block.timestamp + 1 hours + 1);
        for (uint256 k = 0; k < 3; k++) ledgers[k].pruneExpired(exp[k]);
        (seenNever,,,) = _counters(ledgers[0], ent);
        (seenOnReplace,,,) = _counters(ledgers[1], ent);
        (seenOnDrop,,,) = _counters(ledgers[2], ent);
        assertEq(seenNever, 12);
        assertEq(seenOnReplace, 2);
        assertEq(seenOnDrop, 1);
    }

    function test_dropChurnBanByPolicy() public {
        // OnDropOrReplace: churn never accumulates seen
        BundlerRepV2 dropRefund = new BundlerRepV2(bundler, BundlerRepV2.RefundPolicy.OnDropOrReplace);
        _churnDrop(dropRefund, ent, 600);
        (uint256 seen,,,) = _counters(dropRefund, ent);
        assertEq(seen, 0);
        assertEq(uint256(dropRefund.statusOf(ent)), uint256(BundlerRepV2.Status.OK));
        // OnReplace (mp): drop-churn throttles at 101, bans at 501
        _churnDrop(mp, ent, 101);
        (seen,,,) = _counters(mp, ent);
        assertEq(seen, 101);
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.THROTTLED));
        _churnDrop(mp, ent, 399); // seen 500
        bytes32 last = _submit(mp, ent); // 501: banned + purged
        assertEq(uint256(mp.statusOf(ent)), uint256(BundlerRepV2.Status.BANNED));
        assertEq(mp.pendingCount(ent), 0);
        (,,, bool lastPending,,,) = mp.ops(last);
        assertFalse(lastPending); // purged at ban, not pending
        vm.expectRevert(bytes("entity banned"));
        mp.submit(_id(), ent, false, block.timestamp + 7 days);
    }

    function test_refundIncludedExceedsSeenCounterBoundedBySet() public {
        bytes32 a = _submit(mp, ent);
        bytes32 b = _id();
        mp.replace(a, b, false, block.timestamp + 7 days);
        (uint256 seen,, uint256 seenEver,) = _counters(mp, ent);
        assertEq(seen, 1); // refunded
        assertEq(seenEver, 2); // but S holds both ops
        assertTrue(mp.observeIncluded(a)); // replaced op, still in S
        assertTrue(mp.observeIncluded(b));
        uint256 included;
        uint256 includedEver;
        (seen, included, seenEver, includedEver) = _counters(mp, ent);
        assertEq(seen, 1);
        assertEq(included, 2); // included > current seen counter
        assertEq(includedEver, 2);
        assertLe(included, seenEver); // bounded by |S|, not by seen
    }

    function test_refundSaturatesAfterDecay() public {
        bytes32 a = _submit(mp, ent); // seen 1, pending 1
        vm.warp(block.timestamp + 1 hours);
        mp.decay(ent); // seen 1 -> 0, op still pending
        (uint256 seen,, uint256 seenEver,) = _counters(mp, ent);
        assertEq(seen, 0);
        assertEq(mp.pendingCount(ent), 1);
        bytes32 b = _id();
        mp.replace(a, b, false, block.timestamp + 7 days); // no underflow
        (seen,, seenEver,) = _counters(mp, ent);
        assertEq(seen, 1); // saturated refund 0, charge +1
        assertEq(seenEver, 2);
        assertEq(mp.pendingCount(ent), 1);
        // drop-refund saturates the same way
        BundlerRepV2 dropRefund = new BundlerRepV2(bundler, BundlerRepV2.RefundPolicy.OnDropOrReplace);
        bytes32 c = _submit(dropRefund, ent);
        vm.warp(block.timestamp + 1 hours);
        dropRefund.decay(ent);
        vm.prank(bundler);
        dropRefund.drop(c);
        (seen,,,) = _counters(dropRefund, ent);
        assertEq(seen, 0);
    }

    // ---- fuzz ------------------------------------------------

    function testFuzz_prodImpliesFixture(uint256 seen, uint256 included) public view {
        seen = bound(seen, 0, 1e6);
        included = bound(included, 0, 1e5);
        BundlerRepV2.Status p = mp.statusProd(seen, included);
        BundlerRepV2.Status f = mp.statusFixture(seen, included);
        // production is everywhere at most as strict as fixture
        assertLe(uint256(p), uint256(f));
        if (p == BundlerRepV2.Status.BANNED) assertEq(uint256(f), uint256(BundlerRepV2.Status.BANNED));
    }

    function testFuzz_thresholdBoundariesAndGaps(uint256 included) public view {
        included = bound(included, 0, 1e5);
        uint256 fixThr = included * 10 + 11;
        uint256 prodThr = included * 10 + 101;
        assertEq(prodThr - fixThr, 90);
        assertEq(uint256(mp.statusFixture(fixThr - 1, included)), uint256(BundlerRepV2.Status.OK));
        assertEq(uint256(mp.statusFixture(fixThr, included)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusProd(prodThr - 1, included)), uint256(BundlerRepV2.Status.OK));
        assertEq(uint256(mp.statusProd(prodThr, included)), uint256(BundlerRepV2.Status.THROTTLED));
        uint256 fixBan = included * 10 + 51;
        uint256 prodBan = included * 10 + 501;
        assertEq(prodBan - fixBan, 450);
        assertEq(uint256(mp.statusFixture(fixBan - 1, included)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusFixture(fixBan, included)), uint256(BundlerRepV2.Status.BANNED));
        assertEq(uint256(mp.statusProd(prodBan - 1, included)), uint256(BundlerRepV2.Status.THROTTLED));
        assertEq(uint256(mp.statusProd(prodBan, included)), uint256(BundlerRepV2.Status.BANNED));
        // one included op buys exactly ten seen in both forms
        assertEq(mp.bufferProdToBan(0, included + 1) - mp.bufferProdToBan(0, included), 10);
    }

    function testFuzz_decayMarginIdentityTierMonotone(uint256 seen, uint256 included) public view {
        seen = bound(seen, 0, 1e6);
        included = bound(included, 0, 1e5);
        int256 d = mp.margin(seen, included);
        int256 dNext = mp.margin(seen >> 1, included >> 1);
        // 2*d' = d - (seen mod 2) + 10*(included mod 2)
        assertEq(2 * dNext, d - int256(seen % 2) + 10 * int256(included % 2));
        // tier never worsens under one decay step, either form
        assertLe(uint256(mp.statusFixture(seen >> 1, included >> 1)), uint256(mp.statusFixture(seen, included)));
        assertLe(uint256(mp.statusProd(seen >> 1, included >> 1)), uint256(mp.statusProd(seen, included)));
    }
    function testFuzz_replaceChurnByPolicy(uint256 n) public {
        n = bound(n, 0, 60);
        BundlerRepV2 never = new BundlerRepV2(bundler, BundlerRepV2.RefundPolicy.Never);
        bytes32 curNever = _submit(never, ent);
        bytes32 curRefund = _submit(mp, ent);
        for (uint256 i = 0; i < n; i++) {
            bytes32 nxt = _id();
            never.replace(curNever, nxt, false, block.timestamp + 7 days);
            curNever = nxt;
            nxt = _id();
            mp.replace(curRefund, nxt, false, block.timestamp + 7 days);
            curRefund = nxt;
        }
        (uint256 seenNever,,,) = _counters(never, ent);
        (uint256 seenRefund,,,) = _counters(mp, ent);
        assertEq(seenNever, 1 + n);
        assertEq(seenRefund, 1);
        assertEq(never.pendingCount(ent), 1);
        assertEq(mp.pendingCount(ent), 1);
    }
    function testFuzz_intersectionSubset(uint256 seed) public {
        uint256 total = bound(seed, 1, 30);
        bytes32[] memory ids = new bytes32[](total);
        for (uint256 i = 0; i < total; i++) ids[i] = _submit(mp, ent);
        uint256 expectIncluded;
        for (uint256 i = 0; i < total; i++) {
            if ((seed >> (i % 16)) % 2 == 1) {
                assertTrue(mp.observeIncluded(ids[i]));
                expectIncluded++;
            }
        }
        // unseen external ops never credit, however many
        for (uint256 i = 0; i < 5; i++) {
            assertFalse(mp.observeIncluded(bytes32(uint256(0xABC000) + i)));
        }
        (uint256 seen, uint256 included, uint256 seenEver, uint256 includedEver) = _counters(mp, ent);
        assertEq(seen, total);
        assertEq(seenEver, total);
        assertEq(included, expectIncluded);
        assertEq(includedEver, expectIncluded);
        assertEq(mp.pendingCount(ent), total - expectIncluded);
    }
}
