// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @title VotesInvariantV2 — ERC20Votes-style checkpoints + delegation
/// @notice V2 quantifier correction (review finding): V1 restricted
/// delegate targets to the actor set, so its conservation sum was
/// closed by construction and silently assumed every delegatee is
/// in the summed set. That assumption is false in production: an
/// account can delegate to ANY address, and that outside delegatee
/// holds votes while never delegating itself. V2 lets the handler
/// delegate to outside addresses, keeps a deduplicated registry of
/// every delegatee ever named, and asserts the STRONG invariant
/// per delegatee x != 0:  v_x = sum_{a: delegates(a)=x} balance(a),
/// hence sum_{x!=0} v_x = sum_{a: delegates(a)!=0} balance(a)
/// <= totalSupply. The false V1-flavoured proposition "an account
/// that never delegated holds zero votes" is refuted by a directed
/// counterexample (A holds 100, delegates to outside X, X never
/// delegates, v_X = 100). The true proposition is: undelegated
/// BALANCE contributes zero votes.
/// @notice Single-file fixture: minimal VotesToken (delegate, checkpoint
/// arrays with binary-search getPastVotes, timestamp clock, mint/burn/
/// transfer moving voting units) injected, zero placeholders.
/// @dev Semantics mirror OpenZeppelin ERC20Votes + Checkpoints.Trace208:
/// checkpoint = (uint48 timepoint key, uint208 votes); pushing at the
/// same key as the last checkpoint OVERWRITES it (same-timestamp merge);
/// getPastVotes requires timepoint < clock() and returns the value of
/// the last checkpoint with key <= timepoint (upper lookup); total
/// supply is checkpointed on mint/burn and capped at type(uint208).max.
/// delegateBySig is omitted (signature layer, not state machine).
/// @dev Quantifier discipline: conservation, history immutability and
/// checkpoint monotonicity are arbitrary-sequence invariants checked
/// against balance/delegate state and recorded snapshots (not against
/// the checkpoint code re-deriving itself). Same-timestamp merge, flash
/// snapshot isolation and the uint208 ceiling are exact
/// characterizations pinned by unit tests. Counterexamples considered
/// before writing assertions: same-timestamp repeated delegate (merge
/// hides intra-timestamp ordering), self-delegate (no-op move),
/// zero-address delegate (undelegate, votes vanish from every account
/// but balance stays), delegate switch with zero balance (checkpoint
/// written only when votes actually move), flash mint after the
/// snapshot timepoint (invisible to getPastVotes), flash mint+burn
/// inside one timestamp (checkpoint shows end-of-timestamp state),
/// supply above uint208 (mint reverts, cap is on supply not balance).

contract VotesToken {
    struct Checkpoint {
        uint48 key;
        uint208 value;
    }

    string public name = "Votes";
    uint8 public decimals = 18;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => address) public delegates;
    mapping(address => Checkpoint[]) internal _checkpoints;
    Checkpoint[] internal _totalSupplyCheckpoints;

    event DelegateChanged(address indexed delegator, address indexed from, address indexed to);
    event DelegateVotesChanged(address indexed delegate, uint256 previousVotes, uint256 newVotes);

    function clock() public view returns (uint48) {
        return uint48(block.timestamp);
    }

    function numCheckpoints(address account) public view returns (uint256) {
        return _checkpoints[account].length;
    }

    function checkpoints(address account, uint256 pos) public view returns (uint48, uint208) {
        Checkpoint storage cp = _checkpoints[account][pos];
        return (cp.key, cp.value);
    }

    function getVotes(address account) public view returns (uint256) {
        uint256 len = _checkpoints[account].length;
        return len == 0 ? 0 : _checkpoints[account][len - 1].value;
    }

    function getPastVotes(address account, uint256 timepoint) public view returns (uint256) {
        require(timepoint < clock(), "future lookup");
        return _upperLookup(_checkpoints[account], uint48(timepoint));
    }

    function getPastTotalSupply(uint256 timepoint) public view returns (uint256) {
        require(timepoint < clock(), "future lookup");
        return _upperLookup(_totalSupplyCheckpoints, uint48(timepoint));
    }

    function delegate(address delegatee) external {
        address account = msg.sender;
        address old = delegates[account];
        delegates[account] = delegatee;
        emit DelegateChanged(account, old, delegatee);
        _moveDelegateVotes(old, delegatee, balanceOf[account]);
    }

    function mint(address to, uint256 amount) external {
        require(to != address(0), "mint zero");
        uint256 newSupply = totalSupply + amount;
        require(newSupply <= type(uint208).max, "supply cap uint208");
        totalSupply = newSupply;
        balanceOf[to] += amount;
        _push(_totalSupplyCheckpoints, _add, amount);
        _moveDelegateVotes(address(0), delegates[to], amount);
    }

    function burn(address from, uint256 amount) external {
        balanceOf[from] -= amount;
        totalSupply -= amount;
        _push(_totalSupplyCheckpoints, _sub, amount);
        _moveDelegateVotes(delegates[from], address(0), amount);
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        require(to != address(0), "transfer zero");
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        _moveDelegateVotes(delegates[msg.sender], delegates[to], amount);
        return true;
    }

    function _add(uint208 a, uint256 b) internal pure returns (uint208) {
        return a + uint208(b);
    }

    /// @dev Checkpoint subtraction underflow is unreachable, proof:
    /// every _sub amount is bounded by the balance of an account
    /// whose delegate is the checkpoint owner (delegate switch moves
    /// the full balance; burn/transfer first do checked
    /// balanceOf[from] -= amount, so amount <= balance(from) or the
    /// call already reverted). By the strong invariant
    /// v_x = sum_{a: delegates(a)=x} balance(a) >= balance(from),
    /// so a - amount >= 0 always. The uint208 cast is likewise
    /// safe: amount <= totalSupply <= type(uint208).max by the mint
    /// cap. Total-supply _sub is bounded by totalSupply itself.
    function _sub(uint208 a, uint256 b) internal pure returns (uint208) {
        return a - uint208(b);
    }

    function _push(
        Checkpoint[] storage ckpts,
        function(uint208, uint256) internal pure returns (uint208) op,
        uint256 delta
    ) internal {
        uint256 len = ckpts.length;
        uint208 oldValue = len == 0 ? 0 : ckpts[len - 1].value;
        uint208 newValue = op(oldValue, delta);
        uint48 key = clock();
        if (len > 0 && ckpts[len - 1].key == key) {
            ckpts[len - 1].value = newValue;
        } else {
            ckpts.push(Checkpoint({key: key, value: newValue}));
        }
    }

    function _moveDelegateVotes(address from, address to, uint256 amount) internal {
        if (from == to || amount == 0) return;
        if (from != address(0)) {
            uint256 oldVotes = getVotes(from);
            _push(_checkpoints[from], _sub, amount);
            emit DelegateVotesChanged(from, oldVotes, oldVotes - amount);
        }
        if (to != address(0)) {
            uint256 oldVotes = getVotes(to);
            _push(_checkpoints[to], _add, amount);
            emit DelegateVotesChanged(to, oldVotes, oldVotes + amount);
        }
    }

    /// @dev Gas is logarithmic in history length: binary search does
    /// ceil(log2(len+1)) comparisons / checkpoint reads. 1e6
    /// checkpoints -> ~20 reads; 1e7 -> ~24 reads, at 2100 gas per
    /// cold SLOAD ~50,400 gas worst case. Extremely long histories
    /// stay correct and cheap; there is no linear-scan cliff. (uint48
    /// key space itself lasts ~8.9M years of timestamps.)
    function _upperLookup(Checkpoint[] storage ckpts, uint48 key) internal view returns (uint256) {
        uint256 len = ckpts.length;
        uint256 low = 0;
        uint256 high = len;
        while (low < high) {
            uint256 mid = (low + high) / 2;
            if (ckpts[mid].key > key) {
                high = mid;
            } else {
                low = mid + 1;
            }
        }
        return high == 0 ? 0 : ckpts[high - 1].value;
    }
}

contract VotesHandler is Test {
    VotesToken public token;
    address[] public actors;
    /// @dev Outside addresses: NOT in the actor set. They can hold
    /// balance (mint/transfer targets) and be delegated to, but
    /// never call delegate themselves. V1 excluded them, which is
    /// exactly the quantifier hole V2 closes.
    address[] public outsiders;
    /// @dev Every address that can hold balance: actors + outsiders.
    address[] public universe;
    /// @dev Deduplicated registry of every non-zero delegatee ever
    /// named through this handler, in first-named order. The strong
    /// conservation invariant sums over THIS set, not the actors.
    address[] public delegatees;
    mapping(address => bool) internal _seenDelegatee;

    struct Snapshot {
        address account;
        uint256 timepoint;
        uint256 votes;
        uint256 supply;
    }

    Snapshot[] public snapshots;
    uint256 public ghostMinted;
    uint256 public ghostBurned;

    constructor(VotesToken token_, address[] memory actors_, address[] memory outsiders_) {
        token = token_;
        actors = actors_;
        outsiders = outsiders_;
        for (uint256 i = 0; i < actors_.length; i++) {
            universe.push(actors_[i]);
        }
        for (uint256 i = 0; i < outsiders_.length; i++) {
            universe.push(outsiders_[i]);
        }
    }

    function actorCount() public view returns (uint256) {
        return actors.length;
    }

    function universeCount() public view returns (uint256) {
        return universe.length;
    }

    function delegateeCount() public view returns (uint256) {
        return delegatees.length;
    }

    function _registerDelegatee(address x) internal {
        if (x != address(0) && !_seenDelegatee[x]) {
            _seenDelegatee[x] = true;
            delegatees.push(x);
        }
    }

    function snapshotCount() public view returns (uint256) {
        return snapshots.length;
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % actors.length];
    }

    function _holder(uint256 seed) internal view returns (address) {
        return universe[seed % universe.length];
    }

    function mint(uint256 seed, uint256 amount) public {
        amount = bound(amount, 1, 1e24);
        token.mint(_holder(seed), amount);
        ghostMinted += amount;
    }

    function burn(uint256 seed, uint256 amount) public {
        address from = _holder(seed);
        uint256 bal = token.balanceOf(from);
        if (bal == 0) return;
        amount = bound(amount, 1, bal);
        token.burn(from, amount);
        ghostBurned += amount;
    }

    function transfer(uint256 seedFrom, uint256 seedTo, uint256 amount) public {
        address from = _holder(seedFrom);
        address to = _holder(seedTo);
        uint256 bal = token.balanceOf(from);
        if (bal == 0) return;
        amount = bound(amount, 1, bal);
        vm.prank(from);
        token.transfer(to, amount);
    }

    /// @dev Delegate target includes self, OUTSIDE addresses and
    /// zero (undelegate): pick over universe + 1, last maps to
    /// address(0). Every non-zero target is registered (deduped)
    /// so the invariant can sum over all delegatees ever named.
    function delegate(uint256 seedFrom, uint256 seedTo) public {
        address from = _actor(seedFrom);
        uint256 pick = seedTo % (universe.length + 1);
        address to = pick == universe.length ? address(0) : universe[pick];
        _registerDelegatee(to);
        vm.prank(from);
        token.delegate(to);
    }

    /// @dev Warp forward and record history snapshots at the OLD
    /// timepoint: after the warp that timepoint is strictly past, so
    /// getPastVotes there must be immutable forever after.
    function warp(uint256 dt) public {
        uint256 oldT = block.timestamp;
        dt = bound(dt, 1, 1000);
        vm.warp(oldT + dt);
        if (snapshots.length < 24) {
            for (uint256 i = 0; i < universe.length; i++) {
                snapshots.push(
                    Snapshot({
                        account: universe[i],
                        timepoint: oldT,
                        votes: token.getPastVotes(universe[i], oldT),
                        supply: token.getPastTotalSupply(oldT)
                    })
                );
            }
        }
    }
}

contract VotesInvariantV2Test is StdInvariant, Test {
    VotesToken internal token;
    VotesHandler internal handler;
    address[] internal actors;
    address[] internal outsiders;

    address internal alice = address(0xA11CE);
    address internal bob = address(0xB0B);
    address internal carol = address(0xCA401);
    address internal dave = address(0xDA9E);
    // Outside the actor set: never delegate, can hold votes/balance.
    address internal xavier = address(0xBEEF01);
    address internal yara = address(0xBEEF02);

    function setUp() public {
        vm.warp(1_700_000_000);
        token = new VotesToken();
        actors.push(alice);
        actors.push(bob);
        actors.push(carol);
        actors.push(dave);
        outsiders.push(xavier);
        outsiders.push(yara);
        handler = new VotesHandler(token, actors, outsiders);
        targetContract(address(handler));
    }

    // ---- arbitrary-sequence invariants ----

    /// @dev STRONG conservation, per delegatee: for every x != 0
    /// ever named as a delegatee (registry, deduplicated, includes
    /// outside addresses), v_x = sum_{a: delegates(a)=x} balance(a)
    /// over the whole balance-holding universe. Summing gives
    /// sum_{x!=0} v_x = sum_{a: delegates(a)!=0} balance(a)
    /// <= totalSupply. Undelegated BALANCE carries zero votes; an
    /// account that never delegated can still HOLD votes as
    /// someone else's delegatee (see counterexample test).
    function invariant_voteConservation() public view {
        uint256 sumVotes;
        uint256 nd = handler.delegateeCount();
        uint256 nu = handler.universeCount();
        for (uint256 i = 0; i < nd; i++) {
            address x = handler.delegatees(i);
            uint256 expected;
            for (uint256 j = 0; j < nu; j++) {
                address a = handler.universe(j);
                if (token.delegates(a) == x) expected += token.balanceOf(a);
            }
            assertEq(token.getVotes(x), expected);
            sumVotes += expected;
        }
        uint256 sumDelegatedBalances;
        for (uint256 j = 0; j < nu; j++) {
            address a = handler.universe(j);
            if (token.delegates(a) != address(0)) {
                sumDelegatedBalances += token.balanceOf(a);
            }
        }
        assertEq(sumVotes, sumDelegatedBalances);
        assertLe(sumVotes, token.totalSupply());
    }

    function invariant_supplyAccounting() public view {
        assertEq(token.totalSupply(), handler.ghostMinted() - handler.ghostBurned());
        uint256 sumBalances;
        uint256 nu = handler.universeCount();
        for (uint256 i = 0; i < nu; i++) {
            sumBalances += token.balanceOf(handler.universe(i));
        }
        assertEq(sumBalances, token.totalSupply());
    }

    /// @dev Recorded past values never change under later operations:
    /// a push only writes key = clock() and never touches keys
    /// <= clock()-1, and clock() is monotone, so the sealed prefix
    /// is immutable and same-key writes cannot pollute earlier keys.
    /// ORDERING WINDOW, two clock modes: the CURRENT key stays
    /// mutable (same-key overwrite merges intra-key ordering) until
    /// the clock advances past it. In timestamp mode many blocks can
    /// share one timestamp, so that mutable window can span several
    /// blocks and the end-of-timestamp state depends on transaction
    /// ordering across all of them; a snapshot at T is only sealed
    /// once timestamp > T. In block-number mode every block is a new
    /// key, so the window is exactly one block: intra-block ordering
    /// still merges, but the next block seals it. Closed snapshots
    /// (key < clock()) are equally immutable in both modes; only the
    /// length of the still-mutable tail differs.
    function invariant_historyImmutable() public view {
        uint256 n = handler.snapshotCount();
        for (uint256 i = 0; i < n; i++) {
            (address account, uint256 timepoint, uint256 votes, uint256 supply) = handler.snapshots(i);
            assertEq(token.getPastVotes(account, timepoint), votes);
            assertEq(token.getPastTotalSupply(timepoint), supply);
        }
    }

    /// @dev Checkpoint keys strictly increase (same-timestamp pushes
    /// merge), last value equals current votes, keys never future.
    /// Checked at the tail (last two keys) every call for gas; full
    /// order follows inductively: keys only ever append at clock()
    /// which never decreases, and equal keys merge instead of append
    /// (pinned exactly by test_sameTimestampMerge).
    function invariant_checkpointMonotonic() public view {
        uint256 nd = handler.delegateeCount();
        for (uint256 i = 0; i < nd; i++) {
            address x = handler.delegatees(i);
            uint256 n = token.numCheckpoints(x);
            if (n == 0) continue;
            (uint48 lastKey, uint208 lastValue) = token.checkpoints(x, n - 1);
            assertLe(lastKey, token.clock());
            assertEq(uint256(lastValue), token.getVotes(x));
            if (n > 1) {
                (uint48 prevKey,) = token.checkpoints(x, n - 2);
                assertGt(lastKey, prevKey);
            }
        }
    }

    // ---- exact characterizations ----

    function test_undelegatedBalanceZeroVotes() public {
        token.mint(alice, 1000);
        assertEq(token.getVotes(alice), 0);
        vm.prank(alice);
        token.delegate(alice);
        assertEq(token.getVotes(alice), 1000);
        vm.prank(alice);
        token.delegate(address(0));
        assertEq(token.getVotes(alice), 0);
        assertEq(token.balanceOf(alice), 1000);
    }

    function test_delegateSwitchExact() public {
        token.mint(alice, 700);
        vm.prank(alice);
        token.delegate(bob);
        assertEq(token.getVotes(bob), 700);
        vm.prank(alice);
        token.delegate(carol);
        assertEq(token.getVotes(bob), 0);
        assertEq(token.getVotes(carol), 700);
        // transfer moves votes between delegates, not holders
        vm.prank(carol);
        token.delegate(carol);
        vm.prank(alice);
        token.transfer(carol, 200);
        assertEq(token.getVotes(carol), 700); // 500 via alice + 200 own
        token.burn(alice, 500);
        assertEq(token.getVotes(carol), 200);
    }

    function test_sameTimestampMerge() public {
        token.mint(alice, 100);
        vm.prank(alice);
        token.delegate(alice);
        vm.prank(alice);
        token.delegate(bob);
        vm.prank(alice);
        token.delegate(carol);
        // bob got +100 then -100 inside one timestamp: one merged
        // checkpoint, final value 0; intra-timestamp peak invisible.
        assertEq(token.numCheckpoints(bob), 1);
        assertEq(token.getVotes(bob), 0);
        assertEq(token.numCheckpoints(carol), 1);
        assertEq(token.getVotes(carol), 100);
        vm.warp(block.timestamp + 10);
        assertEq(token.getPastVotes(bob, block.timestamp - 10), 0);
    }

    function test_flashMintSnapshotIsolation() public {
        token.mint(alice, 1000);
        vm.prank(alice);
        token.delegate(alice);
        uint256 snapshotT = block.timestamp;
        vm.warp(snapshotT + 100);
        // flash: mint huge, self-delegate, read past, burn all back
        token.mint(bob, 1e24);
        vm.prank(bob);
        token.delegate(bob);
        assertEq(token.getVotes(bob), 1e24);
        assertEq(token.getPastVotes(bob, snapshotT), 0);
        assertEq(token.getPastVotes(alice, snapshotT), 1000);
        assertEq(token.getPastTotalSupply(snapshotT), 1000);
        token.burn(bob, 1e24);
        assertEq(token.getVotes(bob), 0);
    }

    function test_flashSameTimestampEndState() public {
        vm.prank(bob);
        token.delegate(bob);
        uint256 t = block.timestamp;
        token.mint(bob, 1e24);
        token.burn(bob, 1e24);
        vm.warp(t + 1);
        // merged checkpoint records end-of-timestamp state only
        assertEq(token.getPastVotes(bob, t), 0);
        assertEq(token.getPastTotalSupply(t), 0);
    }

    function test_futureLookupReverts() public {
        vm.expectRevert(bytes("future lookup"));
        token.getPastVotes(alice, block.timestamp);
        vm.expectRevert(bytes("future lookup"));
        token.getPastTotalSupply(block.timestamp + 1);
    }

    function test_pastBeforeFirstCheckpointZero() public {
        uint256 t0 = block.timestamp;
        vm.warp(t0 + 50);
        token.mint(alice, 100);
        vm.prank(alice);
        token.delegate(alice);
        vm.warp(t0 + 100);
        assertEq(token.getPastVotes(alice, t0), 0);
        assertEq(token.getPastVotes(alice, t0 + 49), 0);
        assertEq(token.getPastVotes(alice, t0 + 50), 100);
        assertEq(token.getPastTotalSupply(t0 + 49), 0);
    }

    function test_supplyCapUint208() public {
        token.mint(alice, type(uint208).max);
        assertEq(token.totalSupply(), type(uint208).max);
        vm.expectRevert(bytes("supply cap uint208"));
        token.mint(alice, 1);
        // cap is on supply: burn 1, mint 1 elsewhere succeeds
        token.burn(alice, 1);
        token.mint(bob, 1);
        assertEq(token.totalSupply(), type(uint208).max);
    }

    function test_zeroBalanceDelegateWritesNoCheckpoint() public {
        vm.prank(alice);
        token.delegate(bob);
        assertEq(token.numCheckpoints(bob), 0);
        token.mint(alice, 50);
        assertEq(token.getVotes(bob), 50);
        assertEq(token.numCheckpoints(bob), 1);
    }

    /// @dev V2 counterexample: A holds 100 and delegates to outside
    /// X; X never delegates, yet v_X = 100. Refutes "never
    /// delegated => zero votes". True form: undelegated balance
    /// (bob's 50) contributes zero votes to anyone.
    function test_outsideDelegateeHoldsVotes() public {
        token.mint(alice, 100);
        token.mint(bob, 50);
        vm.prank(alice);
        token.delegate(xavier);
        assertEq(token.delegates(xavier), address(0));
        assertEq(token.getVotes(xavier), 100);
        assertEq(token.getVotes(alice), 0);
        assertEq(token.getVotes(bob), 0);
        // strong form on this state: sum over all delegatees
        // {xavier} = delegated balances {alice:100} <= supply 150
        assertEq(token.totalSupply(), 150);
        // switching away drains the outside delegatee exactly
        vm.prank(alice);
        token.delegate(yara);
        assertEq(token.getVotes(xavier), 0);
        assertEq(token.getVotes(yara), 100);
        // burn/transfer of the delegator move outside votes too
        vm.prank(alice);
        token.transfer(bob, 40);
        assertEq(token.getVotes(yara), 60);
        token.burn(alice, 60);
        assertEq(token.getVotes(yara), 0);
    }

    /// @dev Supply vs effective votes are different quantities:
    /// getPastTotalSupply counts ALL supply (<= 2^208-1), effective
    /// votes exclude undelegated balance. At the cap: supply M,
    /// freshly minted undelegated 1 => effective votes M-1.
    function test_supplyVsEffectiveVotesAtCap() public {
        uint256 m = type(uint208).max;
        token.mint(alice, m - 1);
        vm.prank(alice);
        token.delegate(alice);
        token.mint(bob, 1); // undelegated
        assertEq(token.totalSupply(), m);
        assertEq(token.getVotes(alice), m - 1);
        assertEq(token.getVotes(bob), 0);
        uint256 t = block.timestamp;
        vm.warp(t + 1);
        assertEq(token.getPastTotalSupply(t), m);
        assertEq(token.getPastVotes(alice, t), m - 1);
        assertEq(token.getPastVotes(bob, t), 0);
        // delegating the last 1 closes the gap exactly
        vm.prank(bob);
        token.delegate(xavier);
        assertEq(token.getVotes(xavier), 1);
    }

    /// @dev Timestamp-mode mutable window spans blocks: rolling the
    /// block number without advancing the timestamp keeps merging
    /// into the same key; only timestamp > T seals snapshot T.
    /// (Block-number mode would seal at the very next block.)
    function test_sameTimestampWindowAcrossBlocks() public {
        uint256 t = block.timestamp;
        token.mint(alice, 100);
        vm.prank(alice);
        token.delegate(bob);
        vm.roll(block.number + 5); // new blocks, same timestamp
        vm.prank(alice);
        token.delegate(carol);
        vm.roll(block.number + 5);
        vm.prank(alice);
        token.delegate(xavier);
        // all merged into key t: bob/carol transient peaks invisible
        assertEq(token.numCheckpoints(bob), 1);
        assertEq(token.getVotes(bob), 0);
        assertEq(token.getVotes(carol), 0);
        assertEq(token.getVotes(xavier), 100);
        vm.warp(t + 1);
        assertEq(token.getPastVotes(xavier, t), 100);
        assertEq(token.getPastVotes(bob, t), 0);
    }

    // ---- fuzz ----

    /// @dev Binary search vs recorded linear history: delegate to self,
    /// mint at increasing times, every past query returns the balance
    /// as of that timepoint exactly.
    function testFuzz_pastVotesExactHistory(uint256 seed) public {
        vm.prank(alice);
        token.delegate(alice);
        uint256 t = block.timestamp;
        uint256[] memory times = new uint256[](8);
        uint256[] memory bals = new uint256[](8);
        uint256 bal;
        for (uint256 i = 0; i < 8; i++) {
            uint256 dt = 1 + (uint256(keccak256(abi.encode(seed, i))) % 500);
            uint256 amt = 1 + (uint256(keccak256(abi.encode(seed, i, "amt"))) % 1e18);
            t += dt;
            vm.warp(t);
            token.mint(alice, amt);
            bal += amt;
            times[i] = t;
            bals[i] = bal;
        }
        vm.warp(t + 1);
        for (uint256 i = 0; i < 8; i++) {
            assertEq(token.getPastVotes(alice, times[i]), bals[i]);
            if (i > 0) assertEq(token.getPastVotes(alice, times[i] - 1), bals[i - 1]);
        }
    }

    function testFuzz_delegateSwitchConserves(uint256 amt, uint256 move) public {
        amt = bound(amt, 1, 1e24);
        move = bound(move, 0, amt);
        token.mint(alice, amt);
        vm.prank(alice);
        token.delegate(bob);
        vm.prank(alice);
        token.delegate(carol);
        assertEq(token.getVotes(bob), 0);
        assertEq(token.getVotes(carol), amt);
        vm.prank(alice);
        token.transfer(dave, move);
        // dave undelegated: those votes leave every account
        assertEq(token.getVotes(carol), amt - move);
        assertEq(token.getVotes(dave), 0);
    }
}
