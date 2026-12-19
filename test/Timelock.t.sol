// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @title TimelockInvariantV2 — timelock governance execution state machine
/// @notice V2 (review patch): epoch-boundary self-cancel +
/// same-params reschedule inside one batch, future-predecessor
/// schedule-then-unblock, and minDelay lowered to zero. The
/// _afterCall Ready re-check proves only that the CURRENT epoch is
/// Ready again; it does NOT prove the operation was never cancelled
/// during execution (see test_epochBoundary_*).
/// @notice Single-file fixture: minimal TimelockController (schedule /
/// execute / cancel, minDelay, proposer/executor/canceller roles,
/// operation id = hash(target,value,data,predecessor,salt), eta) plus
/// a MockTargetV2, all injected, zero placeholders.
/// @dev Semantics mirror OpenZeppelin TimelockController:
/// _timestamps[id]: 0 = unset, 1 = done sentinel, otherwise eta.
/// Ready iff eta != 0, eta != 1 and eta <= block.timestamp (eta ==
/// now IS executable). Cancel deletes the timestamp, so a cancelled
/// id can be rescheduled; a done id can never be rescheduled.
/// Execute checks ready+predecessor, performs the call, then checks
/// ready AGAIN before marking done: cancel-during-execution and
/// reentrant execute therefore revert the whole transaction.
/// updateDelay is callable only by the timelock itself, i.e. a delay
/// change must itself be scheduled and waited out; already-scheduled
/// operations keep their stored eta regardless of later delay changes.
/// Executor role granted to address(0) opens execution to anyone.
/// @dev Quantifier discipline: no-early-execution, no-replay,
/// cancel-blocks-execution, predecessor gating, role gating and
/// value conservation are arbitrary-sequence invariants checked
/// against ghost bookkeeping. Boundary characterizations pinned by
/// unit tests, counterexamples considered first: eta exactly == now,
/// same data different salt (different id, both live), same id after
/// cancel (reschedulable) vs after done (bricked forever),
/// predecessor cancelled (dependent blocked until predecessor id is
/// rescheduled and executed), cancel/execute same-block ordering
/// (first one wins, second reverts), minDelay raised after scheduling
/// (old eta still honored), execute call failure (state stays Ready,
/// retryable), reentrant execute / cancel during execution (atomic
/// revert, counter rolled back), open executor via address(0).

contract MockTargetV2 {
    uint256 public counter;
    uint256 public totalReceived;
    bool public shouldFail;
    address public reenterTimelock;
    bytes public reenterCalldata;
    bool public reenterArmed;

    event Ping(uint256 value, uint256 counter);

    function setFail(bool f) external {
        shouldFail = f;
    }

    function armReenter(address timelock, bytes calldata payload) external {
        reenterTimelock = timelock;
        reenterCalldata = payload;
        reenterArmed = true;
    }

    function ping() external payable {
        require(!shouldFail, "MockTargetV2: forced failure");
        counter++;
        totalReceived += msg.value;
        emit Ping(msg.value, counter);
        if (reenterArmed) {
            reenterArmed = false;
            (bool ok, bytes memory ret) = reenterTimelock.call(reenterCalldata);
            if (!ok) {
                assembly {
                    revert(add(ret, 32), mload(ret))
                }
            }
        }
    }

    receive() external payable {
        totalReceived += msg.value;
    }
}

contract TimelockV2 {
    bytes32 public constant PROPOSER_ROLE = keccak256("PROPOSER_ROLE");
    bytes32 public constant EXECUTOR_ROLE = keccak256("EXECUTOR_ROLE");
    bytes32 public constant CANCELLER_ROLE = keccak256("CANCELLER_ROLE");
    bytes32 public constant ADMIN_ROLE = keccak256("ADMIN_ROLE");
    uint256 internal constant _DONE_TIMESTAMP = 1;

    enum OperationState {
        Unset,
        Waiting,
        Ready,
        Done
    }

    mapping(bytes32 => mapping(address => bool)) private _roles;
    mapping(bytes32 => uint256) private _timestamps;
    uint256 public minDelay;

    event CallScheduled(
        bytes32 indexed id, address target, uint256 value, bytes data, bytes32 predecessor, uint256 eta
    );
    event CallExecuted(bytes32 indexed id, address target, uint256 value, bytes data);
    event CallCancelled(bytes32 indexed id);
    event MinDelayChange(uint256 oldDelay, uint256 newDelay);
    event RoleGranted(bytes32 indexed role, address indexed account);

    constructor(uint256 minDelay_, address admin, address[] memory proposers, address[] memory executors) {
        minDelay = minDelay_;
        _roles[ADMIN_ROLE][admin] = true;
        _roles[ADMIN_ROLE][address(this)] = true;
        for (uint256 i = 0; i < proposers.length; i++) {
            _roles[PROPOSER_ROLE][proposers[i]] = true;
            _roles[CANCELLER_ROLE][proposers[i]] = true;
        }
        for (uint256 i = 0; i < executors.length; i++) {
            _roles[EXECUTOR_ROLE][executors[i]] = true;
        }
    }

    modifier onlyRole(bytes32 role) {
        require(_roles[role][msg.sender], "TimelockV2: missing role");
        _;
    }

    function hasRole(bytes32 role, address account) public view returns (bool) {
        return _roles[role][account];
    }

    function grantRole(bytes32 role, address account) external onlyRole(ADMIN_ROLE) {
        _roles[role][account] = true;
        emit RoleGranted(role, account);
    }

    function hashOperation(address target, uint256 value, bytes calldata data, bytes32 predecessor, bytes32 salt)
        public
        pure
        returns (bytes32)
    {
        return keccak256(abi.encode(target, value, data, predecessor, salt));
    }

    function hashOperationBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt
    ) public pure returns (bytes32) {
        return keccak256(abi.encode(targets, values, payloads, predecessor, salt));
    }

    function getOperationState(bytes32 id) public view returns (OperationState) {
        uint256 ts = _timestamps[id];
        if (ts == 0) return OperationState.Unset;
        if (ts == _DONE_TIMESTAMP) return OperationState.Done;
        if (ts > block.timestamp) return OperationState.Waiting;
        return OperationState.Ready;
    }

    function getTimestamp(bytes32 id) public view returns (uint256) {
        return _timestamps[id];
    }

    function isOperationPending(bytes32 id) public view returns (bool) {
        OperationState s = getOperationState(id);
        return s == OperationState.Waiting || s == OperationState.Ready;
    }

    function schedule(
        address target,
        uint256 value,
        bytes calldata data,
        bytes32 predecessor,
        bytes32 salt,
        uint256 delay
    ) external onlyRole(PROPOSER_ROLE) {
        bytes32 id = hashOperation(target, value, data, predecessor, salt);
        _schedule(id, delay);
        emit CallScheduled(id, target, value, data, predecessor, block.timestamp + delay);
    }

    function scheduleBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt,
        uint256 delay
    ) external onlyRole(PROPOSER_ROLE) {
        require(targets.length == values.length && targets.length == payloads.length, "TimelockV2: length mismatch");
        bytes32 id = hashOperationBatch(targets, values, payloads, predecessor, salt);
        _schedule(id, delay);
        emit CallScheduled(id, address(0), 0, "", predecessor, block.timestamp + delay);
    }

    function _schedule(bytes32 id, uint256 delay) internal {
        require(getOperationState(id) == OperationState.Unset, "TimelockV2: operation already scheduled");
        require(delay >= minDelay, "TimelockV2: insufficient delay");
        _timestamps[id] = block.timestamp + delay;
    }

    function cancel(bytes32 id) external onlyRole(CANCELLER_ROLE) {
        require(isOperationPending(id), "TimelockV2: operation cannot be cancelled");
        delete _timestamps[id];
        emit CallCancelled(id);
    }

    function execute(address target, uint256 value, bytes calldata data, bytes32 predecessor, bytes32 salt)
        external
        payable
        onlyRoleOrOpenExecutor
    {
        bytes32 id = hashOperation(target, value, data, predecessor, salt);
        _beforeCall(id, predecessor);
        _execute(target, value, data);
        emit CallExecuted(id, target, value, data);
        _afterCall(id);
    }

    function executeBatch(
        address[] calldata targets,
        uint256[] calldata values,
        bytes[] calldata payloads,
        bytes32 predecessor,
        bytes32 salt
    ) external payable onlyRoleOrOpenExecutor {
        require(targets.length == values.length && targets.length == payloads.length, "TimelockV2: length mismatch");
        bytes32 id = hashOperationBatch(targets, values, payloads, predecessor, salt);
        _beforeCall(id, predecessor);
        for (uint256 i = 0; i < targets.length; i++) {
            _execute(targets[i], values[i], payloads[i]);
            emit CallExecuted(id, targets[i], values[i], payloads[i]);
        }
        _afterCall(id);
    }

    modifier onlyRoleOrOpenExecutor() {
        require(
            _roles[EXECUTOR_ROLE][address(0)] || _roles[EXECUTOR_ROLE][msg.sender], "TimelockV2: missing executor role"
        );
        _;
    }

    function _beforeCall(bytes32 id, bytes32 predecessor) internal view {
        require(getOperationState(id) == OperationState.Ready, "TimelockV2: operation is not ready");
        require(
            predecessor == bytes32(0) || getOperationState(predecessor) == OperationState.Done,
            "TimelockV2: missing dependency"
        );
    }

    function _afterCall(bytes32 id) internal {
        require(getOperationState(id) == OperationState.Ready, "TimelockV2: operation is not ready");
        _timestamps[id] = _DONE_TIMESTAMP;
    }

    function _execute(address target, uint256 value, bytes calldata data) internal {
        (bool ok, bytes memory ret) = target.call{value: value}(data);
        if (!ok) {
            assembly {
                revert(add(ret, 32), mload(ret))
            }
        }
    }

    /// @dev Only the timelock itself, i.e. via a scheduled operation
    /// targeting this contract. Existing etas are untouched.
    function updateDelay(uint256 newDelay) external {
        require(msg.sender == address(this), "TimelockV2: caller must be timelock");
        emit MinDelayChange(minDelay, newDelay);
        minDelay = newDelay;
    }

    receive() external payable {}
}

/// @dev Breaks the hash fixed-point: the batch payloads are fixed
/// helper calls, while the helper stores the batch parameters and
/// computes the batch id at runtime, so call 1 can cancel the very
/// batch being executed and call 2 can reschedule identical params.
contract EpochHelper {
    TimelockV2 public timelock;
    address[] public targets;
    uint256[] public values;
    bytes[] public payloads;
    bytes32 public predecessor;
    bytes32 public salt;
    uint256 public cancelCalls;
    uint256 public rescheduleCalls;

    constructor(TimelockV2 timelock_) {
        timelock = timelock_;
    }

    function arm(
        address[] calldata targets_,
        uint256[] calldata values_,
        bytes[] calldata payloads_,
        bytes32 predecessor_,
        bytes32 salt_
    ) external {
        delete targets;
        delete values;
        delete payloads;
        for (uint256 i = 0; i < targets_.length; i++) {
            targets.push(targets_[i]);
            values.push(values_[i]);
            payloads.push(payloads_[i]);
        }
        predecessor = predecessor_;
        salt = salt_;
    }

    function batchId() public view returns (bytes32) {
        return timelock.hashOperationBatch(targets, values, payloads, predecessor, salt);
    }

    function cancelSelf() external {
        cancelCalls++;
        timelock.cancel(batchId());
    }

    function rescheduleSelf(uint256 delay) external {
        rescheduleCalls++;
        timelock.scheduleBatch(targets, values, payloads, predecessor, salt, delay);
    }
}

contract TimelockHandlerV2 is Test {
    TimelockV2 public timelock;
    MockTargetV2 public target;
    address public proposer;
    address public executor;
    address public canceller;
    address public stranger;

    struct Op {
        bytes32 id;
        uint256 value;
        bytes32 salt;
        bytes32 predecessor;
        uint256 eta;
        uint8 ghostState; // 0 unset/cancelled, 1 pending, 2 done
        uint256 executedAt;
        uint256 execCount;
    }

    Op[] public ops;
    uint256 public ghostExecutedValue;
    uint256 public ghostExecutions;
    uint256 public ghostEarlyExecutions;
    uint256 public ghostReplayExecutions;
    uint256 public ghostCancelledExecutions;
    uint256 public ghostPredecessorViolations;
    uint256 internal _saltNonce;

    constructor(
        TimelockV2 timelock_,
        MockTargetV2 target_,
        address proposer_,
        address executor_,
        address canceller_,
        address stranger_
    ) {
        timelock = timelock_;
        target = target_;
        proposer = proposer_;
        executor = executor_;
        canceller = canceller_;
        stranger = stranger_;
    }

    function opsLength() external view returns (uint256) {
        return ops.length;
    }

    function schedule(uint256 valueSeed, uint256 delaySeed, uint256 predSeed, uint256 actorSeed) external {
        uint256 value = bound(valueSeed, 0, 1 ether);
        uint256 delay = bound(delaySeed, 0, 3 days);
        bytes32 predecessor = bytes32(0);
        if (ops.length > 0 && predSeed % 3 == 0) {
            predecessor = ops[predSeed % ops.length].id;
        }
        bytes32 salt = keccak256(abi.encode(++_saltNonce, valueSeed));
        address actor = actorSeed % 4 == 0 ? stranger : proposer;
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes32 id = timelock.hashOperation(address(target), value, data, predecessor, salt);
        vm.prank(actor);
        try timelock.schedule(address(target), value, data, predecessor, salt, delay) {
            ops.push(
                Op({
                    id: id,
                    value: value,
                    salt: salt,
                    predecessor: predecessor,
                    eta: block.timestamp + delay,
                    ghostState: 1,
                    executedAt: 0,
                    execCount: 0
                })
            );
        } catch {}
    }

    function execute(uint256 opSeed, uint256 actorSeed) external {
        if (ops.length == 0) return;
        uint256 idx = opSeed % ops.length;
        Op storage op = ops[idx];
        address actor = actorSeed % 4 == 0 ? stranger : executor;
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        uint8 stateBefore = op.ghostState;
        vm.prank(actor);
        try timelock.execute(address(target), op.value, data, op.predecessor, op.salt) {
            if (block.timestamp < op.eta) ghostEarlyExecutions++;
            if (stateBefore == 2) ghostReplayExecutions++;
            if (stateBefore == 0) ghostCancelledExecutions++;
            if (op.predecessor != bytes32(0)) {
                bool predDone = false;
                for (uint256 i = 0; i < ops.length; i++) {
                    if (ops[i].id == op.predecessor && ops[i].ghostState == 2) predDone = true;
                }
                if (!predDone) ghostPredecessorViolations++;
            }
            op.ghostState = 2;
            op.executedAt = block.timestamp;
            op.execCount++;
            ghostExecutedValue += op.value;
            ghostExecutions++;
        } catch {}
    }

    function cancel(uint256 opSeed, uint256 actorSeed) external {
        if (ops.length == 0) return;
        uint256 idx = opSeed % ops.length;
        Op storage op = ops[idx];
        address actor = actorSeed % 4 == 0 ? stranger : canceller;
        vm.prank(actor);
        try timelock.cancel(op.id) {
            op.ghostState = 0;
        } catch {}
    }

    function warp(uint256 seed) external {
        vm.warp(block.timestamp + bound(seed, 0, 2 days));
    }

    function toggleFail(uint256 seed) external {
        target.setFail(seed % 5 == 0);
    }

    function directUpdateDelay(uint256 seed, uint256 actorSeed) external {
        address actor = actorSeed % 2 == 0 ? proposer : stranger;
        vm.prank(actor);
        try timelock.updateDelay(bound(seed, 0, 7 days)) {} catch {}
    }
}

contract TimelockInvariantV2Test is StdInvariant, Test {
    TimelockV2 internal timelock;
    MockTargetV2 internal target;
    TimelockHandlerV2 internal handler;

    address internal admin = makeAddr("admin");
    address internal proposer = makeAddr("proposer");
    address internal executor = makeAddr("executor");
    address internal canceller = makeAddr("canceller");
    address internal stranger = makeAddr("stranger");
    uint256 internal constant MIN_DELAY = 1 days;

    function setUp() public {
        target = new MockTargetV2();
        address[] memory proposers = new address[](1);
        proposers[0] = proposer;
        address[] memory executors = new address[](1);
        executors[0] = executor;
        timelock = new TimelockV2(MIN_DELAY, admin, proposers, executors);
        bytes32 cancellerRole = timelock.CANCELLER_ROLE();
        vm.prank(admin);
        timelock.grantRole(cancellerRole, canceller);
        vm.deal(address(timelock), 1000 ether);
        vm.warp(1_700_000_000);

        handler = new TimelockHandlerV2(timelock, target, proposer, executor, canceller, stranger);
        bytes4[] memory selectors = new bytes4[](6);
        selectors[0] = TimelockHandlerV2.schedule.selector;
        selectors[1] = TimelockHandlerV2.execute.selector;
        selectors[2] = TimelockHandlerV2.cancel.selector;
        selectors[3] = TimelockHandlerV2.warp.selector;
        selectors[4] = TimelockHandlerV2.toggleFail.selector;
        selectors[5] = TimelockHandlerV2.directUpdateDelay.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
        targetContract(address(handler));
    }

    // ---------- invariants (arbitrary sequence) ----------

    function invariant_neverEarlyNeverReplayNeverCancelled() public view {
        assertEq(handler.ghostEarlyExecutions(), 0);
        assertEq(handler.ghostReplayExecutions(), 0);
        assertEq(handler.ghostCancelledExecutions(), 0);
        assertEq(handler.ghostPredecessorViolations(), 0);
    }

    function invariant_stateMatchesGhost() public view {
        uint256 n = handler.opsLength();
        for (uint256 i = 0; i < n; i++) {
            (bytes32 id,,,,, uint8 ghostState,, uint256 execCount) = handler.ops(i);
            TimelockV2.OperationState s = timelock.getOperationState(id);
            if (ghostState == 0) assertEq(uint256(s), uint256(TimelockV2.OperationState.Unset));
            if (ghostState == 2) assertEq(uint256(s), uint256(TimelockV2.OperationState.Done));
            if (ghostState == 1) {
                assertTrue(s == TimelockV2.OperationState.Waiting || s == TimelockV2.OperationState.Ready);
            }
            assertLe(execCount, 1);
        }
    }

    function invariant_valueAndCounterConservation() public view {
        assertEq(target.counter(), handler.ghostExecutions());
        assertEq(target.totalReceived(), handler.ghostExecutedValue());
        assertEq(address(target).balance, handler.ghostExecutedValue());
    }

    function invariant_minDelayOnlyViaSelfCall() public view {
        // Handler never schedules a self-targeting updateDelay, and all
        // direct attempts must have reverted.
        assertEq(timelock.minDelay(), MIN_DELAY);
    }

    // ---------- helpers ----------

    function _schedule(uint256 value, bytes32 predecessor, bytes32 salt, uint256 delay) internal returns (bytes32 id) {
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        id = timelock.hashOperation(address(target), value, data, predecessor, salt);
        vm.prank(proposer);
        timelock.schedule(address(target), value, data, predecessor, salt, delay);
    }

    function _scheduleExpectRevert(uint256 value, bytes32 predecessor, bytes32 salt, uint256 delay) internal {
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        vm.prank(proposer);
        vm.expectRevert();
        timelock.schedule(address(target), value, data, predecessor, salt, delay);
    }

    function _execute(uint256 value, bytes32 predecessor, bytes32 salt) internal {
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        vm.prank(executor);
        timelock.execute(address(target), value, data, predecessor, salt);
    }

    // ---------- boundary characterizations ----------

    function test_etaBoundary_exactNowExecutable() public {
        bytes32 id = _schedule(0, bytes32(0), bytes32("a"), MIN_DELAY);
        uint256 eta = timelock.getTimestamp(id);
        vm.warp(eta - 1);
        assertEq(uint256(timelock.getOperationState(id)), uint256(TimelockV2.OperationState.Waiting));
        vm.expectRevert();
        _execute(0, bytes32(0), bytes32("a"));
        vm.warp(eta);
        assertEq(uint256(timelock.getOperationState(id)), uint256(TimelockV2.OperationState.Ready));
        _execute(0, bytes32(0), bytes32("a"));
        assertEq(target.counter(), 1);
    }

    function test_delayBelowMinReverts_equalMinOk() public {
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        vm.prank(proposer);
        vm.expectRevert();
        timelock.schedule(address(target), 0, data, bytes32(0), bytes32("b"), MIN_DELAY - 1);
        _schedule(0, bytes32(0), bytes32("b"), MIN_DELAY);
    }

    function test_sameIdConflict_cancelReschedulable_doneBricked() public {
        bytes32 id = _schedule(0, bytes32(0), bytes32("c"), MIN_DELAY);
        _scheduleExpectRevert(0, bytes32(0), bytes32("c"), MIN_DELAY);
        vm.prank(canceller);
        timelock.cancel(id);
        // Cancelled id CAN be rescheduled with a fresh eta.
        bytes32 id2 = _schedule(0, bytes32(0), bytes32("c"), MIN_DELAY);
        assertEq(id, id2);
        vm.warp(block.timestamp + MIN_DELAY);
        _execute(0, bytes32(0), bytes32("c"));
        // Done id can NEVER be rescheduled.
        _scheduleExpectRevert(0, bytes32(0), bytes32("c"), MIN_DELAY);
        // Done id cannot be cancelled or replayed.
        vm.prank(canceller);
        vm.expectRevert();
        timelock.cancel(id);
        vm.expectRevert();
        _execute(0, bytes32(0), bytes32("c"));
        assertEq(target.counter(), 1);
    }

    function test_saltDistinguishesId_sameDataBothLive() public {
        bytes32 id1 = _schedule(0, bytes32(0), bytes32("s1"), MIN_DELAY);
        bytes32 id2 = _schedule(0, bytes32(0), bytes32("s2"), MIN_DELAY);
        assertTrue(id1 != id2);
        vm.warp(block.timestamp + MIN_DELAY);
        _execute(0, bytes32(0), bytes32("s1"));
        _execute(0, bytes32(0), bytes32("s2"));
        assertEq(target.counter(), 2);
    }

    function test_predecessorGating_cancelledPredecessorBlocksUntilRescheduled() public {
        bytes32 pred = _schedule(0, bytes32(0), bytes32("p"), MIN_DELAY);
        _schedule(0, pred, bytes32("d"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        vm.expectRevert();
        _execute(0, pred, bytes32("d"));
        // Cancel predecessor: dependent stays blocked...
        vm.prank(canceller);
        timelock.cancel(pred);
        vm.expectRevert();
        _execute(0, pred, bytes32("d"));
        // ...until the same predecessor id is rescheduled and executed.
        _schedule(0, bytes32(0), bytes32("p"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        _execute(0, bytes32(0), bytes32("p"));
        _execute(0, pred, bytes32("d"));
        assertEq(target.counter(), 2);
    }

    function test_roles_strangerAndCrossRoleRevert_openExecutor() public {
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        vm.prank(stranger);
        vm.expectRevert();
        timelock.schedule(address(target), 0, data, bytes32(0), bytes32("r"), MIN_DELAY);
        bytes32 id = _schedule(0, bytes32(0), bytes32("r"), MIN_DELAY);
        vm.prank(stranger);
        vm.expectRevert();
        timelock.cancel(id);
        vm.warp(block.timestamp + MIN_DELAY);
        vm.prank(proposer);
        vm.expectRevert();
        timelock.execute(address(target), 0, data, bytes32(0), bytes32("r"));
        vm.prank(stranger);
        vm.expectRevert();
        timelock.execute(address(target), 0, data, bytes32(0), bytes32("r"));
        // Grant executor to address(0): execution opens to anyone.
        bytes32 executorRole = timelock.EXECUTOR_ROLE();
        vm.prank(admin);
        timelock.grantRole(executorRole, address(0));
        vm.prank(stranger);
        timelock.execute(address(target), 0, data, bytes32(0), bytes32("r"));
        assertEq(target.counter(), 1);
    }

    function test_executeFailureRollsBack_retryable() public {
        bytes32 id = _schedule(1 ether, bytes32(0), bytes32("f"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        target.setFail(true);
        vm.expectRevert();
        _execute(1 ether, bytes32(0), bytes32("f"));
        assertEq(uint256(timelock.getOperationState(id)), uint256(TimelockV2.OperationState.Ready));
        assertEq(target.counter(), 0);
        target.setFail(false);
        _execute(1 ether, bytes32(0), bytes32("f"));
        assertEq(target.counter(), 1);
        assertEq(address(target).balance, 1 ether);
    }

    function test_cancelExecuteSameBlock_firstWins() public {
        bytes32 id1 = _schedule(0, bytes32(0), bytes32("x1"), MIN_DELAY);
        _schedule(0, bytes32(0), bytes32("x2"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        // Cancel first: execute reverts.
        vm.prank(canceller);
        timelock.cancel(id1);
        vm.expectRevert();
        _execute(0, bytes32(0), bytes32("x1"));
        // Execute first: cancel reverts.
        _execute(0, bytes32(0), bytes32("x2"));
        bytes32 id2 = timelock.hashOperation(
            address(target), 0, abi.encodeCall(MockTargetV2.ping, ()), bytes32(0), bytes32("x2")
        );
        vm.prank(canceller);
        vm.expectRevert();
        timelock.cancel(id2);
    }

    function test_minDelayChangeViaSelfCall_existingEtaHonored() public {
        // Direct updateDelay reverts even for admin.
        vm.prank(admin);
        vm.expectRevert();
        timelock.updateDelay(7 days);
        // Schedule an ordinary op and a delay-raise op.
        bytes32 opId = _schedule(0, bytes32(0), bytes32("keep"), MIN_DELAY);
        uint256 opEta = timelock.getTimestamp(opId);
        bytes memory upd = abi.encodeCall(TimelockV2.updateDelay, (7 days));
        vm.prank(proposer);
        timelock.schedule(address(timelock), 0, upd, bytes32(0), bytes32("upd"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        vm.prank(executor);
        timelock.execute(address(timelock), 0, upd, bytes32(0), bytes32("upd"));
        assertEq(timelock.minDelay(), 7 days);
        // Pre-existing op keeps its eta: executable now despite new delay.
        assertEq(timelock.getTimestamp(opId), opEta);
        _execute(0, bytes32(0), bytes32("keep"));
        // New schedules must meet the new delay.
        _scheduleExpectRevert(0, bytes32(0), bytes32("new"), MIN_DELAY);
        _schedule(0, bytes32(0), bytes32("new"), 7 days);
    }

    function test_reentrantExecute_atomicRevert() public {
        _schedule(0, bytes32(0), bytes32("re"), MIN_DELAY);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory reenter = abi.encodeCall(TimelockV2.execute, (address(target), 0, data, bytes32(0), bytes32("re")));
        // Target needs executor role for the inner call to reach _afterCall.
        bytes32 executorRole = timelock.EXECUTOR_ROLE();
        vm.prank(admin);
        timelock.grantRole(executorRole, address(target));
        target.armReenter(address(timelock), reenter);
        vm.warp(block.timestamp + MIN_DELAY);
        vm.expectRevert();
        _execute(0, bytes32(0), bytes32("re"));
        assertEq(target.counter(), 0);
        bytes32 id = timelock.hashOperation(address(target), 0, data, bytes32(0), bytes32("re"));
        assertEq(uint256(timelock.getOperationState(id)), uint256(TimelockV2.OperationState.Ready));
    }

    function test_cancelDuringExecute_atomicRevert() public {
        bytes32 id = _schedule(0, bytes32(0), bytes32("cd"), MIN_DELAY);
        bytes32 cancellerRole = timelock.CANCELLER_ROLE();
        vm.prank(admin);
        timelock.grantRole(cancellerRole, address(target));
        target.armReenter(address(timelock), abi.encodeCall(TimelockV2.cancel, (id)));
        vm.warp(block.timestamp + MIN_DELAY);
        vm.expectRevert();
        _execute(0, bytes32(0), bytes32("cd"));
        assertEq(target.counter(), 0);
        assertEq(uint256(timelock.getOperationState(id)), uint256(TimelockV2.OperationState.Ready));
    }

    function test_batchAtomicity_oneFailureRevertsAll() public {
        address[] memory targets = new address[](2);
        targets[0] = address(target);
        targets[1] = address(target);
        uint256[] memory values = new uint256[](2);
        bytes[] memory payloads = new bytes[](2);
        payloads[0] = abi.encodeCall(MockTargetV2.ping, ());
        payloads[1] = abi.encodeCall(MockTargetV2.ping, ());
        vm.prank(proposer);
        timelock.scheduleBatch(targets, values, payloads, bytes32(0), bytes32("batch"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        target.setFail(true);
        vm.prank(executor);
        vm.expectRevert();
        timelock.executeBatch(targets, values, payloads, bytes32(0), bytes32("batch"));
        assertEq(target.counter(), 0);
        target.setFail(false);
        vm.prank(executor);
        timelock.executeBatch(targets, values, payloads, bytes32(0), bytes32("batch"));
        assertEq(target.counter(), 2);
    }

    function testFuzz_etaBoundary(uint256 delaySeed, uint256 warpSeed) public {
        uint256 delay = bound(delaySeed, MIN_DELAY, 30 days);
        bytes32 salt = keccak256(abi.encode(delaySeed, warpSeed));
        bytes32 id = _schedule(0, bytes32(0), salt, delay);
        uint256 eta = timelock.getTimestamp(id);
        uint256 t = bound(warpSeed, block.timestamp, eta + 30 days);
        vm.warp(t);
        if (t < eta) {
            vm.expectRevert();
            _execute(0, bytes32(0), salt);
        } else {
            _execute(0, bytes32(0), salt);
            assertEq(target.counter(), 1);
        }
    }

    function testFuzz_saltDistinctIds(bytes32 saltA, bytes32 saltB) public {
        vm.assume(saltA != saltB);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes32 idA = timelock.hashOperation(address(target), 0, data, bytes32(0), saltA);
        bytes32 idB = timelock.hashOperation(address(target), 0, data, bytes32(0), saltB);
        assertTrue(idA != idB);
    }

    // ---------- V2: epoch boundary (review finding C) ----------

    function _epochBatch(TimelockV2 tl, EpochHelper helper, uint256 rescheduleDelay, bytes32 salt)
        internal
        returns (address[] memory targets, uint256[] memory values, bytes[] memory payloads, bytes32 batchId)
    {
        targets = new address[](2);
        targets[0] = address(helper);
        targets[1] = address(helper);
        values = new uint256[](2);
        payloads = new bytes[](2);
        payloads[0] = abi.encodeCall(EpochHelper.cancelSelf, ());
        payloads[1] = abi.encodeCall(EpochHelper.rescheduleSelf, (rescheduleDelay));
        helper.arm(targets, values, payloads, bytes32(0), salt);
        batchId = helper.batchId();
        // Helper needs both roles: cancel own batch + reschedule it.
        vm.startPrank(admin);
        tl.grantRole(tl.CANCELLER_ROLE(), address(helper));
        tl.grantRole(tl.PROPOSER_ROLE(), address(helper));
        vm.stopPrank();
    }

    /// @dev EPOCH BOUNDARY: with minDelay == 0, a batch can cancel
    /// itself (call 1) and reschedule identical params with delay 0
    /// (call 2); eta = now, so the _afterCall Ready re-check passes
    /// and the batch completes as Done. The post-check therefore
    /// proves ONLY that the current epoch is Ready again — it does
    /// NOT prove the operation was never cancelled mid-execution.
    /// Content stays bound to the same id; this is not a content
    /// swap, but any off-chain logic equating "executed" with
    /// "never cancelled" is wrong in the zero-delay regime.
    function test_epochBoundary_selfCancelRescheduleDelay0_passesPostCheck() public {
        address[] memory proposers = new address[](1);
        proposers[0] = proposer;
        address[] memory executors = new address[](1);
        executors[0] = executor;
        TimelockV2 tl0 = new TimelockV2(0, admin, proposers, executors);
        EpochHelper helper = new EpochHelper(tl0);
        (address[] memory targets, uint256[] memory values, bytes[] memory payloads, bytes32 batchId) =
            _epochBatch(tl0, helper, 0, bytes32("epoch0"));
        vm.prank(proposer);
        tl0.scheduleBatch(targets, values, payloads, bytes32(0), bytes32("epoch0"), 0);
        assertEq(uint256(tl0.getOperationState(batchId)), uint256(TimelockV2.OperationState.Ready));
        // Same timestamp: cancel-self + reschedule-self(delay 0)
        // inside one execution, post-check sees Ready, marks Done.
        vm.prank(executor);
        tl0.executeBatch(targets, values, payloads, bytes32(0), bytes32("epoch0"));
        assertEq(helper.cancelCalls(), 1);
        assertEq(helper.rescheduleCalls(), 1);
        assertEq(uint256(tl0.getOperationState(batchId)), uint256(TimelockV2.OperationState.Done));
    }

    /// @dev Contrast: reschedule with delay > 0 lands in Waiting, so
    /// the post-check reverts and the whole batch (including the
    /// self-cancel) rolls back atomically; batch stays Ready.
    function test_epochBoundary_rescheduleDelayPositive_atomicRevert() public {
        address[] memory proposers = new address[](1);
        proposers[0] = proposer;
        address[] memory executors = new address[](1);
        executors[0] = executor;
        TimelockV2 tl0 = new TimelockV2(0, admin, proposers, executors);
        EpochHelper helper = new EpochHelper(tl0);
        (address[] memory targets, uint256[] memory values, bytes[] memory payloads, bytes32 batchId) =
            _epochBatch(tl0, helper, 1, bytes32("epoch1"));
        vm.prank(proposer);
        tl0.scheduleBatch(targets, values, payloads, bytes32(0), bytes32("epoch1"), 0);
        vm.prank(executor);
        vm.expectRevert();
        tl0.executeBatch(targets, values, payloads, bytes32(0), bytes32("epoch1"));
        assertEq(helper.cancelCalls(), 0); // rolled back
        assertEq(helper.rescheduleCalls(), 0);
        assertEq(uint256(tl0.getOperationState(batchId)), uint256(TimelockV2.OperationState.Ready));
    }

    /// @dev Contrast: minDelay > 0 (default fixture, 1 day) — the
    /// delay-0 reschedule inside the batch reverts on insufficient
    /// delay, atomically rolling back the self-cancel. The epoch
    /// hole exists only in the zero-minDelay regime (or after
    /// governance itself lowers minDelay to 0, see below).
    function test_epochBoundary_minDelayPositive_delay0RescheduleReverts() public {
        EpochHelper helper = new EpochHelper(timelock);
        (address[] memory targets, uint256[] memory values, bytes[] memory payloads, bytes32 batchId) =
            _epochBatch(timelock, helper, 0, bytes32("epochD"));
        vm.prank(proposer);
        timelock.scheduleBatch(targets, values, payloads, bytes32(0), bytes32("epochD"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        vm.prank(executor);
        vm.expectRevert();
        timelock.executeBatch(targets, values, payloads, bytes32(0), bytes32("epochD"));
        assertEq(helper.cancelCalls(), 0);
        assertEq(uint256(timelock.getOperationState(batchId)), uint256(TimelockV2.OperationState.Ready));
    }

    // ---------- V2: future predecessor (review finding A/B) ----------

    /// @dev A dependent may be scheduled BEFORE its predecessor
    /// exists: it sits Ready but execution reverts on the missing
    /// dependency until the predecessor (exact same id) is
    /// scheduled, waited out and executed — then it unblocks with
    /// no rescheduling of the dependent.
    /// OFF-CHAIN WARNING: an indexer/listener that caches "Ready"
    /// from CallScheduled and ignores CallCancelled / predecessor
    /// state will misjudge executability; on-chain state is safe,
    /// the misjudgement is purely in the listener. Same content
    /// under a different salt is a different id and does NOT
    /// unblock the dependent (id binds content+predecessor+salt).
    function test_futurePredecessor_scheduleDependentFirst_thenUnblock() public {
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes32 predId = timelock.hashOperation(address(target), 0, data, bytes32(0), bytes32("futureP"));
        // Dependent first, predecessor does not exist yet.
        _schedule(0, predId, bytes32("futureD"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        vm.expectRevert();
        _execute(0, predId, bytes32("futureD"));
        // Same content, different salt: executes, does not unblock.
        _schedule(0, bytes32(0), bytes32("futureP-other"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        _execute(0, bytes32(0), bytes32("futureP-other"));
        vm.expectRevert();
        _execute(0, predId, bytes32("futureD"));
        // Schedule the exact predecessor, wait, execute: unblocked.
        _schedule(0, bytes32(0), bytes32("futureP"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        _execute(0, bytes32(0), bytes32("futureP"));
        _execute(0, predId, bytes32("futureD"));
        assertEq(target.counter(), 3);
    }

    /// @dev Future predecessor cancelled after scheduling: dependent
    /// stays blocked; rescheduling the identical predecessor id
    /// and executing it unblocks (cancel + same-params reschedule
    /// is the unseal path, no dependent reschedule needed).
    function test_futurePredecessor_cancelledThenRescheduled_unseals() public {
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes32 predId = timelock.hashOperation(address(target), 0, data, bytes32(0), bytes32("sealP"));
        _schedule(0, predId, bytes32("sealD"), MIN_DELAY);
        _schedule(0, bytes32(0), bytes32("sealP"), MIN_DELAY);
        vm.prank(canceller);
        timelock.cancel(predId);
        vm.warp(block.timestamp + MIN_DELAY);
        vm.expectRevert();
        _execute(0, predId, bytes32("sealD"));
        _schedule(0, bytes32(0), bytes32("sealP"), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        _execute(0, bytes32(0), bytes32("sealP"));
        _execute(0, predId, bytes32("sealD"));
        assertEq(target.counter(), 2);
    }

    // ---------- V2: minDelay lowered to zero (review finding D) ----------

    function _lowerMinDelayToZero() internal {
        bytes memory upd = abi.encodeCall(TimelockV2.updateDelay, (0));
        vm.prank(proposer);
        timelock.schedule(address(timelock), 0, upd, bytes32(0), bytes32("upd0"), MIN_DELAY);
        // The lowering itself must wait out the old delay.
        vm.prank(executor);
        vm.expectRevert();
        timelock.execute(address(timelock), 0, upd, bytes32(0), bytes32("upd0"));
        assertEq(timelock.minDelay(), MIN_DELAY);
        vm.warp(block.timestamp + MIN_DELAY);
        vm.prank(executor);
        timelock.execute(address(timelock), 0, upd, bytes32(0), bytes32("upd0"));
        assertEq(timelock.minDelay(), 0);
    }

    /// @dev Lowering minDelay to 0 does NOT move existing etas: an
    /// operation scheduled under the old delay keeps its eta and
    /// still cannot execute early. Only NEW operations get the
    /// zero window (schedule + execute in the same timestamp) —
    /// that is governance having set a zero window, not a bypass.
    function test_minDelayLoweredToZero_oldEtaKept_newOpsZeroWindow() public {
        bytes32 oldId = _schedule(0, bytes32(0), bytes32("old"), 3 days);
        uint256 oldEta = timelock.getTimestamp(oldId);
        _lowerMinDelayToZero();
        assertEq(timelock.getTimestamp(oldId), oldEta);
        vm.expectRevert();
        _execute(0, bytes32(0), bytes32("old"));
        // New operation: zero window, same-timestamp full flow.
        _schedule(0, bytes32(0), bytes32("new0"), 0);
        _execute(0, bytes32(0), bytes32("new0"));
        assertEq(target.counter(), 1);
        // Old operation still honours its original eta.
        vm.warp(oldEta);
        _execute(0, bytes32(0), bytes32("old"));
        assertEq(target.counter(), 2);
    }

    /// @dev Cancel + reschedule cannot shorten below the CURRENT
    /// minDelay floor: while minDelay > 0 the rescheduled eta is
    /// now + delay with delay >= minDelay. After governance lowers
    /// minDelay to 0, cancel + reschedule at delay 0 resets eta to
    /// now — again the zero window governance chose, and the epoch
    /// boundary above becomes reachable from that point on.
    function test_minDelayLoweredToZero_cancelRescheduleFloor() public {
        bytes32 id = _schedule(0, bytes32(0), bytes32("floor"), 3 days);
        vm.prank(canceller);
        timelock.cancel(id);
        _scheduleExpectRevert(0, bytes32(0), bytes32("floor"), MIN_DELAY - 1);
        uint256 t0 = block.timestamp;
        _schedule(0, bytes32(0), bytes32("floor"), MIN_DELAY);
        assertEq(timelock.getTimestamp(id), t0 + MIN_DELAY);
        _lowerMinDelayToZero();
        vm.prank(canceller);
        timelock.cancel(id);
        _schedule(0, bytes32(0), bytes32("floor"), 0);
        assertEq(timelock.getTimestamp(id), block.timestamp);
        _execute(0, bytes32(0), bytes32("floor"));
        assertEq(target.counter(), 1);
    }
}
