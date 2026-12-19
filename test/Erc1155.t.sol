// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";
import {stdError} from "forge-std/StdError.sol";

/// @notice V2 after review finding B/C/D. Same minimal ERC1155 model as V1
///         (renamed V2, V1 file untouched); additions are in the receiver,
///         handler ghost and tests below:
///         B. Nested callbacks: ghost must cover ALL subcalls (transfer-back,
///            callback mint of a new id, callback approval), not only the
///            outermost call; outermost-only ghost is shown to diverge.
///         C. Overflow bound: duplicate mint succeeds iff aggregate
///            A <= type(uint256).max - S (S = current supply); a
///            pre-aggregating ghost panics on self-transfer duplicates
///            whose per-item netting succeeds; balanceOfBatch duplicates
///            double-count downstream if summed naively.
///         D. Empty batch callback can change approval: empty-batch success
///            is not full-state identity.
/// @dev Booking is sequential per array item (debit then credit, like OZ _update)
///      and fully done BEFORE the acceptance callback (CEI). Consequences pinned
///      by tests below:
///      - Duplicate ids aggregate: ids=[1,1], amounts=[6,6] against balance 10
///        reverts on the second debit even though each item alone fits; the
///        whole batch is atomic, nothing is partially applied.
///      - Self-transfer duplicates are per-item netting: balance 10,
///        ids=[1,1], amounts=[10,10], from==to succeeds (each debit is
///        immediately re-credited), although the aggregate 20 > 10. An
///        implementation that debits all items before crediting any would
///        revert here; the semantics differ and must be chosen deliberately.
///      - Empty batch arrays are legal no-ops for balances/supply, but the
///        batch acceptance callback STILL fires for contract recipients
///        (OZ behaviour), so "empty" is not "no external call".
///      - A receiver callback observes post-booking balances and may transfer
///        the just-received tokens out reentrantly; supply conservation is a
///        before/after proposition, the callback sees the intermediate state.
interface IERC1155ReceiverV2 {
    function onERC1155Received(address operator, address from, uint256 id, uint256 value, bytes calldata data)
        external
        returns (bytes4);
    function onERC1155BatchReceived(
        address operator,
        address from,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) external returns (bytes4);
}

contract MiniERC1155V2 {
    mapping(uint256 => mapping(address => uint256)) private _balances;
    mapping(address => mapping(address => bool)) private _operatorApprovals;
    mapping(uint256 => uint256) private _totalSupply;

    event TransferSingle(address indexed operator, address indexed from, address indexed to, uint256 id, uint256 value);
    event TransferBatch(
        address indexed operator, address indexed from, address indexed to, uint256[] ids, uint256[] values
    );
    event ApprovalForAll(address indexed account, address indexed operator, bool approved);

    error ZeroAddress();
    error LengthMismatch();
    error InsufficientBalance(address account, uint256 id, uint256 have, uint256 want);
    error NotApproved(address from, address caller);
    error UnsafeRecipient(address to);
    error ApproveToSelf();

    bytes4 internal constant SINGLE_MAGIC = 0xf23a6e61;
    bytes4 internal constant BATCH_MAGIC = 0xbc197c81;

    function balanceOf(address account, uint256 id) public view returns (uint256) {
        if (account == address(0)) revert ZeroAddress();
        return _balances[id][account];
    }

    function balanceOfBatch(address[] calldata accounts, uint256[] calldata ids)
        public
        view
        returns (uint256[] memory out)
    {
        if (accounts.length != ids.length) revert LengthMismatch();
        out = new uint256[](accounts.length);
        for (uint256 i = 0; i < accounts.length; i++) {
            out[i] = balanceOf(accounts[i], ids[i]);
        }
    }

    function totalSupply(uint256 id) public view returns (uint256) {
        return _totalSupply[id];
    }

    function setApprovalForAll(address operator, bool approved) public {
        if (operator == msg.sender) revert ApproveToSelf();
        _operatorApprovals[msg.sender][operator] = approved;
        emit ApprovalForAll(msg.sender, operator, approved);
    }

    function isApprovedForAll(address account, address operator) public view returns (bool) {
        return _operatorApprovals[account][operator];
    }

    function safeTransferFrom(address from, address to, uint256 id, uint256 value, bytes calldata data) public {
        if (from != msg.sender && !isApprovedForAll(from, msg.sender)) revert NotApproved(from, msg.sender);
        if (to == address(0)) revert ZeroAddress();
        _debit(from, id, value);
        _balances[id][to] += value;
        emit TransferSingle(msg.sender, from, to, id, value);
        _checkSingle(msg.sender, from, to, id, value, data);
    }

    function safeBatchTransferFrom(
        address from,
        address to,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) public {
        if (ids.length != values.length) revert LengthMismatch();
        if (from != msg.sender && !isApprovedForAll(from, msg.sender)) revert NotApproved(from, msg.sender);
        if (to == address(0)) revert ZeroAddress();
        for (uint256 i = 0; i < ids.length; i++) {
            _debit(from, ids[i], values[i]);
            _balances[ids[i]][to] += values[i];
        }
        emit TransferBatch(msg.sender, from, to, ids, values);
        _checkBatch(msg.sender, from, to, ids, values, data);
    }

    /// @dev Permissionless mint: test scaffold only, no production access control.
    function mint(address to, uint256 id, uint256 value, bytes calldata data) public {
        if (to == address(0)) revert ZeroAddress();
        _balances[id][to] += value;
        _totalSupply[id] += value;
        emit TransferSingle(msg.sender, address(0), to, id, value);
        _checkSingle(msg.sender, address(0), to, id, value, data);
    }

    function mintBatch(address to, uint256[] calldata ids, uint256[] calldata values, bytes calldata data) public {
        if (ids.length != values.length) revert LengthMismatch();
        if (to == address(0)) revert ZeroAddress();
        for (uint256 i = 0; i < ids.length; i++) {
            _balances[ids[i]][to] += values[i];
            _totalSupply[ids[i]] += values[i];
        }
        emit TransferBatch(msg.sender, address(0), to, ids, values);
        _checkBatch(msg.sender, address(0), to, ids, values, data);
    }

    function burn(address from, uint256 id, uint256 value) public {
        if (from != msg.sender && !isApprovedForAll(from, msg.sender)) revert NotApproved(from, msg.sender);
        _debit(from, id, value);
        _totalSupply[id] -= value;
        emit TransferSingle(msg.sender, from, address(0), id, value);
    }

    function burnBatch(address from, uint256[] calldata ids, uint256[] calldata values) public {
        if (ids.length != values.length) revert LengthMismatch();
        if (from != msg.sender && !isApprovedForAll(from, msg.sender)) revert NotApproved(from, msg.sender);
        for (uint256 i = 0; i < ids.length; i++) {
            _debit(from, ids[i], values[i]);
            _totalSupply[ids[i]] -= values[i];
        }
        emit TransferBatch(msg.sender, from, address(0), ids, values);
    }

    function _debit(address from, uint256 id, uint256 value) internal {
        uint256 have = _balances[id][from];
        if (have < value) revert InsufficientBalance(from, id, have, value);
        _balances[id][from] = have - value;
    }

    function _checkSingle(address operator, address from, address to, uint256 id, uint256 value, bytes calldata data)
        internal
    {
        if (to.code.length == 0) return;
        bytes4 ret = IERC1155ReceiverV2(to).onERC1155Received(operator, from, id, value, data);
        if (ret != SINGLE_MAGIC) revert UnsafeRecipient(to);
    }

    function _checkBatch(
        address operator,
        address from,
        address to,
        uint256[] calldata ids,
        uint256[] calldata values,
        bytes calldata data
    ) internal {
        if (to.code.length == 0) return;
        bytes4 ret = IERC1155ReceiverV2(to).onERC1155BatchReceived(operator, from, ids, values, data);
        if (ret != BATCH_MAGIC) revert UnsafeRecipient(to);
    }
}

/// @notice Receiver whose batch callback performs nested subcalls:
///         transfer-back, mint of a (possibly new) id, and approval change.
///         EmptyApprove mode changes approval inside an EMPTY batch callback.
contract NestedReceiver1155V2 is IERC1155ReceiverV2 {
    enum Mode {
        Accept,
        Nested,
        EmptyApprove
    }

    MiniERC1155V2 public token;
    Mode public mode;
    address public backTo;
    uint256 public backId;
    uint256 public backAmt;
    uint256 public mintId;
    uint256 public mintAmt;
    address public approveOperator;
    uint256 public batchCalls;
    uint256 public singleCalls;
    bool private _busy;

    constructor(MiniERC1155V2 token_) {
        token = token_;
    }

    function configure(
        Mode mode_,
        address backTo_,
        uint256 backId_,
        uint256 backAmt_,
        uint256 mintId_,
        uint256 mintAmt_,
        address approveOperator_
    ) public {
        mode = mode_;
        backTo = backTo_;
        backId = backId_;
        backAmt = backAmt_;
        mintId = mintId_;
        mintAmt = mintAmt_;
        approveOperator = approveOperator_;
    }

    function onERC1155Received(address, address, uint256, uint256, bytes calldata) external returns (bytes4) {
        singleCalls++;
        return 0xf23a6e61;
    }

    function onERC1155BatchReceived(address, address, uint256[] calldata ids, uint256[] calldata, bytes calldata)
        external
        returns (bytes4)
    {
        batchCalls++;
        if (_busy) return 0xbc197c81;
        if (mode == Mode.EmptyApprove && ids.length == 0) {
            // D: an empty batch moves no tokens, yet this callback flips
            // operator approval for everything this contract holds.
            token.setApprovalForAll(approveOperator, true);
            return 0xbc197c81;
        }
        if (mode == Mode.Nested) {
            _busy = true;
            if (backAmt > 0) {
                uint256[] memory bIds = new uint256[](1);
                uint256[] memory bVals = new uint256[](1);
                bIds[0] = backId;
                bVals[0] = backAmt;
                token.safeBatchTransferFrom(address(this), backTo, bIds, bVals, "");
            }
            if (mintAmt > 0) token.mint(address(this), mintId, mintAmt, "");
            if (approveOperator != address(0)) token.setApprovalForAll(approveOperator, true);
            _busy = false;
        }
        return 0xbc197c81;
    }
}

/// @notice Naive pre-aggregating ghost helper: sums amounts before booking.
///         C: this panics on duplicate self-transfer amounts whose sum
///         overflows, although the token's per-item netting succeeds.
contract PreAggregateGhostV2 {
    function sum(uint256 a, uint256 b) public pure returns (uint256) {
        return a + b;
    }
}

/// @notice Handler whose ghost covers nested callback subcalls (B):
///         nestedTransfer books outer transfer + transfer-back + callback
///         mint + callback approval. Outermost-only ghost would diverge.
contract Erc1155HandlerV2 is Test {
    MiniERC1155V2 public token;
    NestedReceiver1155V2 public receiver;
    address[3] public actors; // alice, bob, receiver
    address public sink;
    address public stranger;
    uint256 public constant MAX_ID = 4; // batch ids 0..2, nested mint id 3

    mapping(uint256 => uint256) public ghostSupply;
    mapping(address => mapping(uint256 => uint256)) public ghostBalance;
    mapping(address => mapping(address => bool)) public ghostApproval;
    uint256 public unauthorizedSuccess;
    uint256 public nestedSuccess;

    constructor(MiniERC1155V2 token_, NestedReceiver1155V2 receiver_) {
        token = token_;
        receiver = receiver_;
        actors[0] = makeAddr("alice");
        actors[1] = makeAddr("bob");
        actors[2] = address(receiver_);
        sink = makeAddr("sink");
        stranger = makeAddr("stranger");
    }

    function seed() public {
        token.mint(actors[0], 0, 100_000, "");
        token.mint(actors[0], 1, 100_000, "");
        ghostBalance[actors[0]][0] += 100_000;
        ghostBalance[actors[0]][1] += 100_000;
        ghostSupply[0] += 100_000;
        ghostSupply[1] += 100_000;
    }

    function _arrays(uint256 seed_) internal pure returns (uint256[] memory ids, uint256[] memory values) {
        uint256 len = seed_ % 4; // 0..3
        ids = new uint256[](len);
        values = new uint256[](len);
        for (uint256 i = 0; i < len; i++) {
            uint256 h = uint256(keccak256(abi.encode(seed_, i)));
            ids[i] = h % 3;
            values[i] = (h >> 8) % 51;
        }
    }

    function _acceptMode() internal {
        receiver.configure(NestedReceiver1155V2.Mode.Accept, address(0), 0, 0, 0, 0, address(0));
    }

    function mintBatch(uint256 actorSeed, uint256 seed_) public {
        _acceptMode();
        address to = actors[actorSeed % 3];
        (uint256[] memory ids, uint256[] memory values) = _arrays(seed_);
        try token.mintBatch(to, ids, values, "") {
            for (uint256 i = 0; i < ids.length; i++) {
                ghostBalance[to][ids[i]] += values[i];
                ghostSupply[ids[i]] += values[i];
            }
        } catch {}
    }

    function batchTransfer(uint256 fromSeed, uint256 toSeed, uint256 seed_) public {
        _acceptMode();
        address from = actors[fromSeed % 3];
        address to = actors[toSeed % 3];
        (uint256[] memory ids, uint256[] memory values) = _arrays(seed_);
        vm.prank(from);
        try token.safeBatchTransferFrom(from, to, ids, values, "") {
            for (uint256 i = 0; i < ids.length; i++) {
                ghostBalance[from][ids[i]] -= values[i];
                ghostBalance[to][ids[i]] += values[i];
            }
        } catch {}
    }

    function burnBatch(uint256 actorSeed, uint256 seed_) public {
        _acceptMode();
        address from = actors[actorSeed % 3];
        (uint256[] memory ids, uint256[] memory values) = _arrays(seed_);
        vm.prank(from);
        try token.burnBatch(from, ids, values) {
            for (uint256 i = 0; i < ids.length; i++) {
                ghostBalance[from][ids[i]] -= values[i];
                ghostSupply[ids[i]] -= values[i];
            }
        } catch {}
    }

    /// B: alice -> receiver batch; callback transfers part back to alice,
    /// mints id 3 to receiver, approves sink. Ghost books every subcall.
    function nestedTransfer(uint256 seed_) public {
        uint256 amt = 1 + (seed_ % 50);
        uint256 backAmt = amt / 2;
        uint256 mintAmt = seed_ % 11;
        receiver.configure(NestedReceiver1155V2.Mode.Nested, actors[0], 0, backAmt, 3, mintAmt, sink);
        uint256[] memory ids = new uint256[](1);
        uint256[] memory values = new uint256[](1);
        ids[0] = 0;
        values[0] = amt;
        vm.prank(actors[0]);
        try token.safeBatchTransferFrom(actors[0], address(receiver), ids, values, "") {
            nestedSuccess++;
            ghostBalance[actors[0]][0] -= amt;
            ghostBalance[address(receiver)][0] += amt;
            ghostBalance[address(receiver)][0] -= backAmt; // nested transfer-back
            ghostBalance[actors[0]][0] += backAmt;
            ghostBalance[address(receiver)][3] += mintAmt; // callback mint
            ghostSupply[3] += mintAmt;
            ghostApproval[address(receiver)][sink] = true; // callback approval
        } catch {}
        _acceptMode();
    }

    function setApproval(uint256 actorSeed, bool approved) public {
        address account = actors[actorSeed % 2];
        vm.prank(account);
        token.setApprovalForAll(sink, approved);
        ghostApproval[account][sink] = approved;
    }

    function unauthorizedAttempt(uint256 fromSeed, uint256 seed_) public {
        _acceptMode();
        address from = actors[fromSeed % 3];
        (uint256[] memory ids, uint256[] memory values) = _arrays(seed_);
        vm.prank(stranger);
        try token.safeBatchTransferFrom(from, stranger, ids, values, "") {
            unauthorizedSuccess++;
        } catch {}
    }
}

contract Erc1155InvariantV2Test is StdInvariant, Test {
    MiniERC1155V2 internal token;
    NestedReceiver1155V2 internal receiver;
    NestedReceiver1155V2 internal receiverB;
    Erc1155HandlerV2 internal handler;
    PreAggregateGhostV2 internal preAgg;
    address internal alice = makeAddr("alice");
    address internal bob = makeAddr("bob");
    address internal sink = makeAddr("sink");
    address internal attacker = makeAddr("attacker");

    function setUp() public {
        token = new MiniERC1155V2();
        receiver = new NestedReceiver1155V2(token);
        receiverB = new NestedReceiver1155V2(token);
        handler = new Erc1155HandlerV2(token, receiver);
        preAgg = new PreAggregateGhostV2();
        handler.seed();
        bytes4[] memory selectors = new bytes4[](6);
        selectors[0] = Erc1155HandlerV2.mintBatch.selector;
        selectors[1] = Erc1155HandlerV2.batchTransfer.selector;
        selectors[2] = Erc1155HandlerV2.burnBatch.selector;
        selectors[3] = Erc1155HandlerV2.nestedTransfer.selector;
        selectors[4] = Erc1155HandlerV2.setApproval.selector;
        selectors[5] = Erc1155HandlerV2.unauthorizedAttempt.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
        targetContract(address(handler));
    }

    function _ids2(uint256 a, uint256 b) internal pure returns (uint256[] memory ids) {
        ids = new uint256[](2);
        ids[0] = a;
        ids[1] = b;
    }

    function _one(uint256 a) internal pure returns (uint256[] memory ids) {
        ids = new uint256[](1);
        ids[0] = a;
    }

    /// B invariant: ghost (covering nested subcalls) == chain, per id.
    function invariant_ghostCoversNestedSubcalls() public view {
        for (uint256 id = 0; id < handler.MAX_ID(); id++) {
            uint256 sum = 0;
            for (uint256 a = 0; a < 3; a++) {
                address actor = handler.actors(a);
                assertEq(token.balanceOf(actor, id), handler.ghostBalance(actor, id));
                sum += token.balanceOf(actor, id);
            }
            assertEq(sum, token.totalSupply(id));
            assertEq(token.totalSupply(id), handler.ghostSupply(id));
        }
        assertEq(token.isApprovedForAll(address(receiver), sink), handler.ghostApproval(address(receiver), sink));
        assertEq(handler.unauthorizedSuccess(), 0);
    }

    /// B: nested transfer-back + callback mint of new id + callback approval.
    /// Full ghost matches chain; outermost-only ghost provably diverges.
    function testB_nestedCallbackFullGhostVsOuterOnly() public {
        token.mint(alice, 11, 100, "");
        receiver.configure(NestedReceiver1155V2.Mode.Nested, alice, 11, 30, 9, 7, sink);
        vm.prank(alice);
        token.safeBatchTransferFrom(alice, address(receiver), _one(11), _one(100), "");

        // Chain truth.
        assertEq(token.balanceOf(alice, 11), 30); // 100 - 100 + 30 back
        assertEq(token.balanceOf(address(receiver), 11), 70);
        assertEq(token.balanceOf(address(receiver), 9), 7); // callback mint
        assertEq(token.totalSupply(11), 100);
        assertEq(token.totalSupply(9), 7);
        assertTrue(token.isApprovedForAll(address(receiver), sink));

        // Outermost-only ghost (books only alice->receiver 100 of id 1)
        // diverges on every nested effect: this is the finding's counterexample.
        uint256 outerGhostAlice = 0;
        uint256 outerGhostReceiver9 = 0;
        bool outerGhostApproval = false;
        assertTrue(outerGhostAlice != token.balanceOf(alice, 11));
        assertTrue(outerGhostReceiver9 != token.balanceOf(address(receiver), 9));
        assertTrue(outerGhostApproval != token.isApprovedForAll(address(receiver), sink));
    }

    /// B depth 2: A's callback transfers to B; B's callback transfers to
    /// sink and mints. Ghost must cover both nesting levels.
    function testB_nestedDepth2() public {
        token.mint(alice, 11, 100, "");
        receiverB.configure(NestedReceiver1155V2.Mode.Nested, sink, 11, 25, 8, 3, address(0));
        receiver.configure(NestedReceiver1155V2.Mode.Nested, address(receiverB), 11, 60, 9, 5, address(0));
        vm.prank(alice);
        token.safeBatchTransferFrom(alice, address(receiver), _one(11), _one(100), "");
        assertEq(token.balanceOf(alice, 11), 0);
        assertEq(token.balanceOf(address(receiver), 11), 40); // 100 - 60 to B
        assertEq(token.balanceOf(address(receiverB), 11), 35); // 60 - 25 to sink
        assertEq(token.balanceOf(sink, 11), 25);
        assertEq(token.balanceOf(address(receiver), 9), 5);
        assertEq(token.balanceOf(address(receiverB), 8), 3);
        assertEq(token.totalSupply(11), 100);
        assertEq(token.totalSupply(8), 3);
        assertEq(token.totalSupply(9), 5);
    }

    /// B fuzz: arbitrary outer amount / back amount / callback mint.
    function testFuzzB_nestedAmounts(uint256 amt, uint256 back, uint256 mintAmt) public {
        amt = bound(amt, 1, 1e18);
        back = bound(back, 0, amt);
        mintAmt = bound(mintAmt, 0, 1e18);
        token.mint(alice, 11, amt, "");
        receiver.configure(NestedReceiver1155V2.Mode.Nested, alice, 11, back, 9, mintAmt, sink);
        vm.prank(alice);
        token.safeBatchTransferFrom(alice, address(receiver), _one(11), _one(amt), "");
        assertEq(token.balanceOf(alice, 11), back);
        assertEq(token.balanceOf(address(receiver), 11), amt - back);
        assertEq(token.balanceOf(address(receiver), 9), mintAmt);
        assertEq(token.totalSupply(9), mintAmt);
        assertTrue(token.isApprovedForAll(address(receiver), sink));
    }

    /// C: duplicate mint overflow bound. S = max - 10: aggregate A = 10
    /// succeeds exactly, A = 11 reverts (Panic) atomically, supply intact.
    function testC_duplicateMintOverflowBoundExact() public {
        uint256 maxU = type(uint256).max;
        token.mint(alice, 11, maxU - 10, "");
        assertEq(token.totalSupply(11), maxU - 10);
        // A = 6 + 6 = 12 > M - S = 10: second item overflows, all rolls back.
        vm.expectRevert(stdError.arithmeticError);
        token.mintBatch(bob, _ids2(11, 11), _ids2(6, 6), "");
        assertEq(token.totalSupply(11), maxU - 10);
        assertEq(token.balanceOf(bob, 11), 0);
        // A = 6 + 4 = 10 == M - S: succeeds, supply saturates at max.
        token.mintBatch(bob, _ids2(11, 11), _ids2(6, 4), "");
        assertEq(token.totalSupply(11), maxU);
        assertEq(token.balanceOf(bob, 11), 10);
        // Any further positive mint reverts; zero mint still succeeds.
        vm.expectRevert(stdError.arithmeticError);
        token.mint(bob, 11, 1, "");
        token.mint(bob, 11, 0, "");
        assertEq(token.totalSupply(11), maxU);
    }

    /// C fuzz: duplicate mint succeeds iff a1 + a2 <= M - S.
    function testFuzzC_duplicateMintBound(uint256 headroom, uint256 a1, uint256 a2) public {
        uint256 maxU = type(uint256).max;
        headroom = bound(headroom, 0, 1000);
        a1 = bound(a1, 0, 2000);
        a2 = bound(a2, 0, 2000);
        token.mint(alice, 11, maxU - headroom, "");
        if (a1 + a2 <= headroom) {
            token.mintBatch(bob, _ids2(11, 11), _ids2(a1, a2), "");
            assertEq(token.totalSupply(11), maxU - headroom + a1 + a2);
            assertEq(token.balanceOf(bob, 11), a1 + a2);
        } else {
            vm.expectRevert(stdError.arithmeticError);
            token.mintBatch(bob, _ids2(11, 11), _ids2(a1, a2), "");
            assertEq(token.totalSupply(11), maxU - headroom);
            assertEq(token.balanceOf(bob, 11), 0);
        }
    }

    /// C: self-transfer duplicates whose aggregate overflows uint256 still
    /// succeed by per-item netting; a pre-aggregating ghost panics first.
    function testC_selfTransferAggregateOverflowGhostPanicsTokenSucceeds() public {
        uint256 bal = type(uint256).max / 2 + 1;
        token.mint(alice, 11, bal, "");
        vm.expectRevert(stdError.arithmeticError);
        preAgg.sum(bal, bal); // naive ghost aggregation panics
        vm.prank(alice);
        token.safeBatchTransferFrom(alice, alice, _ids2(11, 11), _ids2(bal, bal), "");
        assertEq(token.balanceOf(alice, 11), bal);
        assertEq(token.totalSupply(11), bal);
    }

    /// C: balanceOfBatch duplicate entries return the balance twice;
    /// summing them downstream double-counts against totalSupply.
    function testC_balanceOfBatchDuplicatesDoubleCount() public {
        token.mint(alice, 11, 10, "");
        address[] memory accounts = new address[](2);
        accounts[0] = alice;
        accounts[1] = alice;
        uint256[] memory bals = token.balanceOfBatch(accounts, _ids2(11, 11));
        assertEq(bals[0], 10);
        assertEq(bals[1], 10);
        assertEq(bals[0] + bals[1], 20);
        assertTrue(bals[0] + bals[1] != token.totalSupply(11)); // naive sum = 2x supply
    }

    /// D: empty batch to a contract fires callback, which flips approval;
    /// balances/supply unchanged, yet attacker can then drain. Empty-batch
    /// success is NOT full-state identity.
    function testD_emptyBatchCallbackChangesApprovalThenDrain() public {
        token.mint(address(receiver), 11, 50, "");
        assertFalse(token.isApprovedForAll(address(receiver), attacker));
        receiver.configure(NestedReceiver1155V2.Mode.EmptyApprove, address(0), 0, 0, 0, 0, attacker);
        uint256[] memory empty = new uint256[](0);
        vm.prank(alice);
        token.safeBatchTransferFrom(alice, address(receiver), empty, empty, "");
        // No tokens moved...
        assertEq(token.balanceOf(address(receiver), 11), 50);
        assertEq(token.balanceOf(alice, 11), 0);
        assertEq(token.totalSupply(11), 50);
        // ...but approval state changed inside the empty-batch callback.
        assertTrue(token.isApprovedForAll(address(receiver), attacker));
        // Attacker now drains as operator.
        vm.prank(attacker);
        token.safeBatchTransferFrom(address(receiver), attacker, _one(11), _one(50), "");
        assertEq(token.balanceOf(attacker, 11), 50);
        assertEq(token.balanceOf(address(receiver), 11), 0);
    }

    /// D variant: empty mintBatch callback does the same; empty batch to an
    /// EOA fires no callback and changes nothing (contrast).
    function testD_emptyMintBatchApproveAndEoaContrast() public {
        token.mint(address(receiver), 2, 9, "");
        receiver.configure(NestedReceiver1155V2.Mode.EmptyApprove, address(0), 0, 0, 0, 0, attacker);
        uint256[] memory empty = new uint256[](0);
        token.mintBatch(address(receiver), empty, empty, "");
        assertTrue(token.isApprovedForAll(address(receiver), attacker));
        assertEq(token.balanceOf(address(receiver), 2), 9);

        uint256 callsBefore = receiver.batchCalls();
        vm.prank(alice);
        token.safeBatchTransferFrom(alice, bob, empty, empty, ""); // EOA: no callback
        assertEq(receiver.batchCalls(), callsBefore);
        assertFalse(token.isApprovedForAll(bob, attacker));
    }
}
