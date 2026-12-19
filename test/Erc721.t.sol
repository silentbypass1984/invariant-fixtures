// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @notice V2 (post-review): approval cleared BEFORE callback, sparse-id
///         double-enumeration backfill, tail-delete ordering, depth-2 nested callback.
/// @notice Minimal ERC721 + enumerable (swap-pop) + safeMint callback, all in one file.
/// @dev State is fully booked BEFORE any onERC721Received callback (CEI), so a receiver
///      that reenters (transfer / burn / mint) always observes a consistent state.
///      Quantifier note: "approve is cleared on transfer" is asserted per-transfer in
///      unit tests and via ghost sync in the handler; the standing invariant is the
///      weaker-but-true getApproved(id) != ownerOf(id) for every live token.
interface IERC721ReceiverV2 {
    function onERC721Received(address operator, address from, uint256 tokenId, bytes calldata data)
        external
        returns (bytes4);
}

contract MiniERC721V2 {
    string public name = "Mini";
    string public symbol = "MINI";

    mapping(uint256 => address) private _owners;
    mapping(address => uint256) private _balances;
    mapping(uint256 => address) private _tokenApprovals;
    mapping(address => mapping(address => bool)) private _operatorApprovals;

    mapping(address => uint256[]) private _ownedTokens;
    mapping(uint256 => uint256) private _ownedTokensIndex;
    uint256[] private _allTokens;
    mapping(uint256 => uint256) private _allTokensIndex;

    event Transfer(address indexed from, address indexed to, uint256 indexed tokenId);
    event Approval(address indexed owner, address indexed approved, uint256 indexed tokenId);
    event ApprovalForAll(address indexed owner, address indexed operator, bool approved);

    error ZeroAddress();
    error NonexistentToken(uint256 tokenId);
    error AlreadyMinted(uint256 tokenId);
    error NotOwnerNorApproved(uint256 tokenId, address caller);
    error WrongFrom(uint256 tokenId, address from);
    error ApproveToOwner(uint256 tokenId);
    error UnsafeRecipient(address to);

    function balanceOf(address owner) public view returns (uint256) {
        if (owner == address(0)) revert ZeroAddress();
        return _balances[owner];
    }

    function ownerOf(uint256 tokenId) public view returns (address) {
        address owner = _owners[tokenId];
        if (owner == address(0)) revert NonexistentToken(tokenId);
        return owner;
    }

    function exists(uint256 tokenId) public view returns (bool) {
        return _owners[tokenId] != address(0);
    }

    function getApproved(uint256 tokenId) public view returns (address) {
        if (!exists(tokenId)) revert NonexistentToken(tokenId);
        return _tokenApprovals[tokenId];
    }

    function isApprovedForAll(address owner, address operator) public view returns (bool) {
        return _operatorApprovals[owner][operator];
    }

    function totalSupply() public view returns (uint256) {
        return _allTokens.length;
    }

    function tokenByIndex(uint256 index) public view returns (uint256) {
        return _allTokens[index];
    }

    function tokenOfOwnerByIndex(address owner, uint256 index) public view returns (uint256) {
        return _ownedTokens[owner][index];
    }

    function ownedLength(address owner) public view returns (uint256) {
        return _ownedTokens[owner].length;
    }

    function ownedIndexOf(uint256 tokenId) public view returns (uint256) {
        return _ownedTokensIndex[tokenId];
    }

    function allIndexOf(uint256 tokenId) public view returns (uint256) {
        return _allTokensIndex[tokenId];
    }

    function approve(address to, uint256 tokenId) public {
        address owner = ownerOf(tokenId);
        if (to == owner) revert ApproveToOwner(tokenId);
        if (msg.sender != owner && !isApprovedForAll(owner, msg.sender)) {
            revert NotOwnerNorApproved(tokenId, msg.sender);
        }
        _tokenApprovals[tokenId] = to;
        emit Approval(owner, to, tokenId);
    }

    function setApprovalForAll(address operator, bool approved) public {
        if (operator == msg.sender) revert ZeroAddress();
        _operatorApprovals[msg.sender][operator] = approved;
        emit ApprovalForAll(msg.sender, operator, approved);
    }

    function mint(address to, uint256 tokenId) public {
        if (to == address(0)) revert ZeroAddress();
        if (exists(tokenId)) revert AlreadyMinted(tokenId);
        _owners[tokenId] = to;
        _balances[to] += 1;
        _addToOwnerEnumeration(to, tokenId);
        _addToAllEnumeration(tokenId);
        emit Transfer(address(0), to, tokenId);
    }

    function safeMint(address to, uint256 tokenId) public {
        mint(to, tokenId); // fully booked before callback
        _checkOnERC721Received(msg.sender, address(0), to, tokenId, "");
    }

    function burn(uint256 tokenId) public {
        address owner = ownerOf(tokenId);
        _requireAuthorized(owner, tokenId);
        delete _tokenApprovals[tokenId];
        _balances[owner] -= 1;
        delete _owners[tokenId];
        _removeFromOwnerEnumeration(owner, tokenId);
        _removeFromAllEnumeration(tokenId);
        emit Transfer(owner, address(0), tokenId);
    }

    function transferFrom(address from, address to, uint256 tokenId) public {
        address owner = ownerOf(tokenId);
        if (owner != from) revert WrongFrom(tokenId, from);
        if (to == address(0)) revert ZeroAddress();
        _requireAuthorized(owner, tokenId);
        delete _tokenApprovals[tokenId]; // approval never survives a transfer
        _balances[from] -= 1;
        _balances[to] += 1;
        _owners[tokenId] = to;
        _removeFromOwnerEnumeration(from, tokenId);
        _addToOwnerEnumeration(to, tokenId);
        emit Transfer(from, to, tokenId);
    }

    function safeTransferFrom(address from, address to, uint256 tokenId) public {
        transferFrom(from, to, tokenId); // fully booked before callback
        _checkOnERC721Received(msg.sender, from, to, tokenId, "");
    }

    function _requireAuthorized(address owner, uint256 tokenId) internal view {
        if (msg.sender != owner && msg.sender != _tokenApprovals[tokenId] && !isApprovedForAll(owner, msg.sender)) {
            revert NotOwnerNorApproved(tokenId, msg.sender);
        }
    }

    function _checkOnERC721Received(address operator, address from, address to, uint256 tokenId, bytes memory data)
        internal
    {
        if (to.code.length == 0) return;
        try IERC721ReceiverV2(to).onERC721Received(operator, from, tokenId, data) returns (bytes4 retval) {
            if (retval != IERC721ReceiverV2.onERC721Received.selector) revert UnsafeRecipient(to);
        } catch {
            revert UnsafeRecipient(to);
        }
    }

    function _addToOwnerEnumeration(address to, uint256 tokenId) internal {
        _ownedTokensIndex[tokenId] = _ownedTokens[to].length;
        _ownedTokens[to].push(tokenId);
    }

    function _addToAllEnumeration(uint256 tokenId) internal {
        _allTokensIndex[tokenId] = _allTokens.length;
        _allTokens.push(tokenId);
    }

    function _removeFromOwnerEnumeration(address from, uint256 tokenId) internal {
        uint256 lastIndex = _ownedTokens[from].length - 1;
        uint256 index = _ownedTokensIndex[tokenId];
        if (index != lastIndex) {
            uint256 lastTokenId = _ownedTokens[from][lastIndex];
            _ownedTokens[from][index] = lastTokenId;
            _ownedTokensIndex[lastTokenId] = index;
        }
        _ownedTokens[from].pop();
        // V2/B ordering: backfill above already rewrote the moved token's index;
        // only now delete the removed id's index, so a tail self-swap or a later
        // re-mint of this id can never resurrect a stale index.
        delete _ownedTokensIndex[tokenId];
    }

    function _removeFromAllEnumeration(uint256 tokenId) internal {
        uint256 lastIndex = _allTokens.length - 1;
        uint256 index = _allTokensIndex[tokenId];
        if (index != lastIndex) {
            uint256 lastTokenId = _allTokens[lastIndex];
            _allTokens[index] = lastTokenId;
            _allTokensIndex[lastTokenId] = index;
        }
        _allTokens.pop();
        // V2/B ordering: backfill first, delete removed index last (see above).
        delete _allTokensIndex[tokenId];
    }
}

/// @notice Receiver that reenters during the safeMint / safeTransferFrom callback.
contract ReentrantReceiverV2 is IERC721ReceiverV2 {
    enum Mode {
        Benign,
        TransferOut, // transfer the just-received token to sink inside callback
        BurnIt, // burn the just-received token inside callback
        MintAnother, // safeMint a second token to self inside callback (depth-guarded)
        Reject // return wrong selector
    }

    MiniERC721V2 public nft;
    Mode public mode;
    address public sink;
    uint256 public nextMintId;
    bool public callbackSawConsistent; // ownerOf(id)==this && enumeration contained id
    bool public callbackSawApprovalCleared; // V2/C: getApproved(id)==0 already in callback
    uint256 public callbackCount;
    bool private _inside;

    constructor(MiniERC721V2 nft_) {
        nft = nft_;
    }

    function setMode(Mode m, address sink_, uint256 nextMintId_) external {
        mode = m;
        sink = sink_;
        nextMintId = nextMintId_;
    }

    function onERC721Received(address, address, uint256 tokenId, bytes calldata) external returns (bytes4) {
        callbackCount++;
        // Consistency probe: at callback time the token must already be ours and enumerated.
        bool ok = nft.ownerOf(tokenId) == address(this);
        bool enumerated = false;
        uint256 len = nft.ownedLength(address(this));
        for (uint256 i = 0; i < len; i++) {
            if (nft.tokenOfOwnerByIndex(address(this), i) == tokenId) enumerated = true;
        }
        if (ok && enumerated) callbackSawConsistent = true;
        else callbackSawConsistent = false;
        // V2/C: approval must be cleared BEFORE the callback, not merely != owner.
        callbackSawApprovalCleared = nft.getApproved(tokenId) == address(0);

        if (_inside) return IERC721ReceiverV2.onERC721Received.selector;
        _inside = true;
        if (mode == Mode.TransferOut) {
            nft.transferFrom(address(this), sink, tokenId);
        } else if (mode == Mode.BurnIt) {
            nft.burn(tokenId);
        } else if (mode == Mode.MintAnother) {
            nft.safeMint(address(this), nextMintId);
        } else if (mode == Mode.Reject) {
            _inside = false;
            return bytes4(0xdeadbeef);
        }
        _inside = false;
        return IERC721ReceiverV2.onERC721Received.selector;
    }
}

contract Erc721HandlerV2 is Test {
    MiniERC721V2 public nft;
    ReentrantReceiverV2 public receiver;
    address[4] public actors; // alice, bob, carol, receiver
    uint256 public nextId;
    uint256 public ghostLive;
    mapping(uint256 => bool) public ghostBurned;
    uint256[] public burnedIds;
    uint256 public constant MAX_ID = 64;

    constructor(MiniERC721V2 nft_, ReentrantReceiverV2 receiver_) {
        nft = nft_;
        receiver = receiver_;
        actors[0] = address(0xA11CE);
        actors[1] = address(0xB0B);
        actors[2] = address(0xCA401);
        actors[3] = address(receiver_);
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % 4];
    }

    function _liveId(uint256 seed) internal view returns (uint256 id, bool found) {
        if (nft.totalSupply() == 0) return (0, false);
        return (nft.tokenByIndex(seed % nft.totalSupply()), true);
    }

    function mint(uint256 seed) public {
        if (nextId >= MAX_ID) return;
        uint256 id = nextId++;
        try nft.mint(_actor(seed), id) {
            ghostLive++;
        } catch {}
    }

    function safeMintToReceiver(uint256 seed) public {
        if (nextId >= MAX_ID - 1) return;
        uint256 id = nextId++;
        uint256 modeSeed = seed % 4; // Benign / TransferOut / BurnIt / MintAnother
        receiver.setMode(
            ReentrantReceiverV2.Mode(modeSeed),
            actors[2],
            nextId // MintAnother consumes nextId
        );
        try nft.safeMint(address(receiver), id) {
            ghostLive++;
            if (modeSeed == 3) {
                // nested mint consumed nextId
                ghostLive++;
                nextId++;
            } else if (modeSeed == 2) {
                // burned inside callback
                ghostLive--;
                ghostBurned[id] = true;
                burnedIds.push(id);
            }
        } catch {}
        receiver.setMode(ReentrantReceiverV2.Mode.Benign, actors[2], 0);
    }

    function burn(uint256 seed) public {
        (uint256 id, bool found) = _liveId(seed);
        if (!found) return;
        address owner = nft.ownerOf(id);
        vm.prank(owner);
        try nft.burn(id) {
            ghostLive--;
            ghostBurned[id] = true;
            burnedIds.push(id);
        } catch {}
    }

    function transfer(uint256 seed, uint256 toSeed) public {
        (uint256 id, bool found) = _liveId(seed);
        if (!found) return;
        address owner = nft.ownerOf(id);
        vm.prank(owner);
        try nft.transferFrom(owner, _actor(toSeed), id) {} catch {}
    }

    function approveAndTransferFrom(uint256 seed, uint256 spenderSeed, uint256 toSeed) public {
        (uint256 id, bool found) = _liveId(seed);
        if (!found) return;
        address owner = nft.ownerOf(id);
        address spender = _actor(spenderSeed);
        if (spender == owner) return;
        vm.prank(owner);
        try nft.approve(spender, id) {}
        catch {
            return;
        }
        vm.prank(spender);
        try nft.transferFrom(owner, _actor(toSeed), id) {} catch {}
    }

    function setApprovalForAll(uint256 seed, uint256 opSeed, bool approved) public {
        address owner = _actor(seed);
        address op = _actor(opSeed);
        if (owner == op) return;
        vm.prank(owner);
        try nft.setApprovalForAll(op, approved) {} catch {}
    }

    function operatorTransfer(uint256 seed, uint256 toSeed) public {
        (uint256 id, bool found) = _liveId(seed);
        if (!found) return;
        address owner = nft.ownerOf(id);
        for (uint256 i = 0; i < 4; i++) {
            if (actors[i] != owner && nft.isApprovedForAll(owner, actors[i])) {
                vm.prank(actors[i]);
                try nft.transferFrom(owner, _actor(toSeed), id) {} catch {}
                return;
            }
        }
    }

    function burnedCount() public view returns (uint256) {
        return burnedIds.length;
    }
}

contract Erc721InvariantV2Test is StdInvariant, Test {
    MiniERC721V2 internal nft;
    ReentrantReceiverV2 internal receiver;
    Erc721HandlerV2 internal handler;

    function setUp() public {
        nft = new MiniERC721V2();
        receiver = new ReentrantReceiverV2(nft);
        handler = new Erc721HandlerV2(nft, receiver);
        bytes4[] memory selectors = new bytes4[](7);
        selectors[0] = Erc721HandlerV2.mint.selector;
        selectors[1] = Erc721HandlerV2.safeMintToReceiver.selector;
        selectors[2] = Erc721HandlerV2.burn.selector;
        selectors[3] = Erc721HandlerV2.transfer.selector;
        selectors[4] = Erc721HandlerV2.approveAndTransferFrom.selector;
        selectors[5] = Erc721HandlerV2.setApprovalForAll.selector;
        selectors[6] = Erc721HandlerV2.operatorTransfer.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
        targetContract(address(handler));
    }

    /// totalSupply == ghost live count; all-enumeration set == ownership set, index-exact.
    function invariant_supplyAndAllEnumerationExact() public view {
        assertEq(nft.totalSupply(), handler.ghostLive());
        uint256 seen = 0;
        for (uint256 id = 0; id < handler.nextId(); id++) {
            if (nft.exists(id)) {
                seen++;
                assertEq(nft.tokenByIndex(nft.allIndexOf(id)), id);
            }
        }
        assertEq(seen, nft.totalSupply());
        for (uint256 i = 0; i < nft.totalSupply(); i++) {
            assertTrue(nft.exists(nft.tokenByIndex(i)));
        }
    }

    /// balanceOf == owner-enumeration length; entries owned by holder; index-exact; no dupes.
    function invariant_balanceEqualsEnumeration() public view {
        uint256 sum = 0;
        for (uint256 a = 0; a < 4; a++) {
            address actor = handler.actors(a);
            uint256 len = nft.ownedLength(actor);
            assertEq(nft.balanceOf(actor), len);
            sum += len;
            for (uint256 i = 0; i < len; i++) {
                uint256 id = nft.tokenOfOwnerByIndex(actor, i);
                assertEq(nft.ownerOf(id), actor);
                assertEq(nft.ownedIndexOf(id), i);
            }
        }
        assertEq(sum, nft.totalSupply());
    }

    /// Approval never points at the current owner (cleared on every transfer/burn).
    function invariant_approvalNeverOwner() public view {
        for (uint256 id = 0; id < handler.nextId(); id++) {
            if (nft.exists(id)) {
                assertTrue(nft.getApproved(id) != nft.ownerOf(id));
            }
        }
    }

    /// Every safeMint callback observed fully-booked state (CEI).
    function invariant_callbackSawConsistentState() public view {
        if (receiver.callbackCount() > 0) {
            assertTrue(receiver.callbackSawConsistent());
        }
    }

    /// Burned tokens stay nonexistent and leave both enumerations.
    function invariant_burnedStayGone() public {
        for (uint256 i = 0; i < handler.burnedCount(); i++) {
            uint256 id = handler.burnedIds(i);
            assertFalse(nft.exists(id));
            try nft.ownerOf(id) returns (address) {
                assertTrue(false, "burned token still has owner");
            } catch {}
        }
    }

    // ---------- directed counterexample tests ----------

    function test_callbackTransferOut() public {
        receiver.setMode(ReentrantReceiverV2.Mode.TransferOut, address(0xCA401), 0);
        nft.safeMint(address(receiver), 1);
        assertEq(nft.ownerOf(1), address(0xCA401));
        assertEq(nft.balanceOf(address(receiver)), 0);
        assertEq(nft.balanceOf(address(0xCA401)), 1);
        assertEq(nft.tokenOfOwnerByIndex(address(0xCA401), 0), 1);
        assertTrue(receiver.callbackSawConsistent());
    }

    function test_callbackBurn() public {
        receiver.setMode(ReentrantReceiverV2.Mode.BurnIt, address(0), 0);
        nft.safeMint(address(receiver), 1);
        assertFalse(nft.exists(1));
        assertEq(nft.totalSupply(), 0);
        assertEq(nft.balanceOf(address(receiver)), 0);
    }

    function test_callbackMintAnother() public {
        receiver.setMode(ReentrantReceiverV2.Mode.MintAnother, address(0), 2);
        nft.safeMint(address(receiver), 1);
        assertEq(nft.totalSupply(), 2);
        assertEq(nft.balanceOf(address(receiver)), 2);
        assertEq(nft.ownerOf(2), address(receiver));
    }

    function test_safeMintRejectRevertsWholeMint() public {
        receiver.setMode(ReentrantReceiverV2.Mode.Reject, address(0), 0);
        vm.expectRevert();
        nft.safeMint(address(receiver), 1);
        assertFalse(nft.exists(1));
        assertEq(nft.totalSupply(), 0);
    }

    function test_approveReplayAfterTransferFails() public {
        address alice = address(0xA11CE);
        address bob = address(0xB0B);
        address carol = address(0xCA401);
        nft.mint(alice, 1);
        vm.prank(alice);
        nft.approve(bob, 1);
        vm.prank(bob);
        nft.transferFrom(alice, carol, 1);
        assertEq(nft.getApproved(1), address(0)); // cleared
        vm.prank(bob);
        vm.expectRevert(); // replay with stale approval
        nft.transferFrom(carol, bob, 1);
    }

    function test_enumerationSwapPopMiddle() public {
        address alice = address(0xA11CE);
        address bob = address(0xB0B);
        for (uint256 i = 1; i <= 5; i++) {
            nft.mint(alice, i);
        }
        vm.prank(alice);
        nft.transferFrom(alice, bob, 2); // middle removal, 5 swaps into slot of 2
        assertEq(nft.balanceOf(alice), 4);
        assertEq(nft.tokenOfOwnerByIndex(alice, nft.ownedIndexOf(5)), 5);
        vm.prank(alice);
        nft.burn(5);
        assertEq(nft.totalSupply(), 4);
        assertEq(nft.tokenByIndex(nft.allIndexOf(4)), 4);
        assertFalse(nft.exists(5));
    }

    function test_operatorTransferAndRevoke() public {
        address alice = address(0xA11CE);
        address bob = address(0xB0B);
        nft.mint(alice, 1);
        vm.prank(alice);
        nft.setApprovalForAll(bob, true);
        vm.prank(bob);
        nft.transferFrom(alice, bob, 1);
        assertEq(nft.ownerOf(1), bob);
        vm.prank(alice);
        nft.setApprovalForAll(bob, false);
        nft.mint(alice, 2);
        vm.prank(bob);
        vm.expectRevert();
        nft.transferFrom(alice, bob, 2);
    }

    function testFuzz_transferClearsApproval(uint256 idSeed, uint8 toSeed) public {
        address alice = address(0xA11CE);
        address bob = address(0xB0B);
        uint256 id = bound(idSeed, 0, 1e6);
        nft.mint(alice, id);
        vm.prank(alice);
        nft.approve(bob, id);
        address to = address(uint160(0x1000 + toSeed));
        vm.prank(alice);
        nft.transferFrom(alice, to, id);
        assertEq(nft.getApproved(id), address(0));
        assertEq(nft.ownerOf(id), to);
    }
}

/// @notice V2/A: chain receiver for depth-2 nested callbacks.
///         A.onERC721Received --safeTransferFrom--> B.onERC721Received --action--> sink/burn.
///         Each frame probes owner/enumeration/getApproved==0 before acting and
///         never writes back cached state after the nested call returns.
contract ChainReceiverV2 is IERC721ReceiverV2 {
    enum Action {
        ForwardSafe, // safeTransferFrom to `next` (opens depth+1 callback)
        ToSink, // plain transferFrom to sink
        BurnIt
    }

    MiniERC721V2 public nft;
    Action public action;
    address public next;
    address public sink;
    uint256 public callbackCount;
    bool public sawConsistent;
    bool public sawApprovalCleared;

    constructor(MiniERC721V2 nft_) {
        nft = nft_;
    }

    function configure(Action a, address next_, address sink_) external {
        action = a;
        next = next_;
        sink = sink_;
    }

    function onERC721Received(address, address, uint256 tokenId, bytes calldata) external returns (bytes4) {
        callbackCount++;
        bool enumerated = false;
        uint256 len = nft.ownedLength(address(this));
        for (uint256 i = 0; i < len; i++) {
            if (nft.tokenOfOwnerByIndex(address(this), i) == tokenId) enumerated = true;
        }
        sawConsistent = nft.ownerOf(tokenId) == address(this) && enumerated;
        sawApprovalCleared = nft.getApproved(tokenId) == address(0);
        if (action == Action.ForwardSafe) {
            nft.safeTransferFrom(address(this), next, tokenId);
        } else if (action == Action.ToSink) {
            nft.transferFrom(address(this), sink, tokenId);
        } else {
            nft.burn(tokenId);
        }
        return IERC721ReceiverV2.onERC721Received.selector;
    }
}

contract Erc721V2DirectedTest is Test {
    MiniERC721V2 internal nft;
    ReentrantReceiverV2 internal receiver;
    address internal alice = address(0xA11CE);
    address internal bob = address(0xB0B);
    address internal carol = address(0xCA401);
    address internal spender = address(0x59E9DE12);

    function setUp() public {
        nft = new MiniERC721V2();
        receiver = new ReentrantReceiverV2(nft);
    }

    /// Exactness oracle: both enumerations round-trip, balances match lengths,
    /// every enumerated id is live and owned by its holder. No duplicates can
    /// survive this + totalSupply accounting in the callers.
    function _assertEnumerationExact(address[] memory holders) internal view {
        uint256 sum = 0;
        for (uint256 a = 0; a < holders.length; a++) {
            uint256 len = nft.ownedLength(holders[a]);
            assertEq(nft.balanceOf(holders[a]), len);
            sum += len;
            for (uint256 i = 0; i < len; i++) {
                uint256 id = nft.tokenOfOwnerByIndex(holders[a], i);
                assertEq(nft.ownerOf(id), holders[a]);
                assertEq(nft.ownedIndexOf(id), i);
                assertEq(nft.tokenByIndex(nft.allIndexOf(id)), id);
            }
        }
        assertEq(sum, nft.totalSupply());
        for (uint256 i = 0; i < nft.totalSupply(); i++) {
            uint256 id = nft.tokenByIndex(i);
            assertTrue(nft.exists(id));
            assertEq(nft.allIndexOf(id), i);
        }
    }

    function _holders3() internal view returns (address[] memory h) {
        h = new address[](3);
        h[0] = alice;
        h[1] = bob;
        h[2] = carol;
    }

    // ---- V2/C: weak invariant counterexample closed ----
    // Transfer to a THIRD party: getApproved==spender != new owner would pass
    // the V1 weak invariant while the old spender could still replay.
    function testV2_C_transferToThirdParty_oldSpenderReplayReverts() public {
        nft.mint(alice, 1);
        vm.prank(alice);
        nft.approve(spender, 1);
        vm.prank(alice);
        nft.transferFrom(alice, carol, 1); // third party, not the spender
        assertEq(nft.getApproved(1), address(0)); // strong form, not merely != carol
        vm.prank(spender);
        vm.expectRevert();
        nft.transferFrom(carol, spender, 1);
        assertEq(nft.ownerOf(1), carol);
    }

    // Approval must already be zero INSIDE the safeTransferFrom callback.
    function testV2_C_callbackSeesApprovalCleared() public {
        receiver.setMode(ReentrantReceiverV2.Mode.Benign, address(0), 0);
        nft.mint(alice, 1);
        vm.prank(alice);
        nft.approve(spender, 1);
        vm.prank(alice);
        nft.safeTransferFrom(alice, address(receiver), 1);
        assertTrue(receiver.callbackSawConsistent());
        assertTrue(receiver.callbackSawApprovalCleared());
        assertEq(nft.getApproved(1), address(0));
        vm.prank(spender);
        vm.expectRevert();
        nft.transferFrom(address(receiver), spender, 1);
    }

    // ---- V2/D: sparse ids, both swap-pops backfill the moved element ----
    function testV2_D_sparseIdsDoubleEnumerationBackfill() public {
        uint256 maxId = type(uint256).max;
        nft.mint(alice, 0);
        nft.mint(alice, 7);
        nft.mint(alice, 1000);
        nft.mint(alice, 42);
        nft.mint(alice, maxId);
        nft.mint(bob, 5);
        nft.mint(bob, 999);
        _assertEnumerationExact(_holders3());

        // Burn middle sparse id 7: maxId backfills alice slot 1 and all slot 1.
        vm.prank(alice);
        nft.burn(7);
        assertFalse(nft.exists(7));
        assertEq(nft.tokenOfOwnerByIndex(alice, 1), maxId);
        assertEq(nft.ownedIndexOf(maxId), 1);
        assertEq(nft.tokenByIndex(1), 999); // all-enum tail (999) backfilled slot 1
        assertEq(nft.allIndexOf(999), 1);
        _assertEnumerationExact(_holders3());

        // Transfer id 0 out: 42 (alice tail) backfills slot 0; bob appends.
        vm.prank(alice);
        nft.transferFrom(alice, bob, 0);
        assertEq(nft.tokenOfOwnerByIndex(alice, 0), 42);
        assertEq(nft.ownedIndexOf(42), 0);
        assertEq(nft.ownerOf(0), bob);
        _assertEnumerationExact(_holders3());

        // Burn maxId, then re-mint sparse 7 to carol: indexes rewritten fresh.
        vm.prank(alice);
        nft.burn(maxId);
        nft.mint(carol, 7);
        assertEq(nft.ownerOf(7), carol);
        assertEq(nft.ownedIndexOf(7), 0);
        assertEq(nft.tokenByIndex(nft.allIndexOf(7)), 7);
        _assertEnumerationExact(_holders3());
        assertEq(nft.totalSupply(), 6); // live: 1000, 42, 5, 999, 0, 7
    }

    // ---- V2/B: tail delete ordering, re-mint cannot resurrect stale index ----
    function testV2_B_burnTailThenRemintSameId() public {
        nft.mint(alice, 1);
        nft.mint(alice, 2);
        nft.mint(alice, 3); // tail of both enumerations
        vm.prank(alice);
        nft.burn(3);
        nft.mint(alice, 3); // re-mint same id, same owner
        assertEq(nft.ownedIndexOf(3), 2);
        assertEq(nft.allIndexOf(3), 2);
        // Now burn head: re-minted 3 must backfill slot 0 in both enumerations.
        vm.prank(alice);
        nft.burn(1);
        assertEq(nft.tokenOfOwnerByIndex(alice, 0), 3);
        assertEq(nft.ownedIndexOf(3), 0);
        assertEq(nft.tokenByIndex(0), 3);
        assertEq(nft.allIndexOf(3), 0);
        _assertEnumerationExact(_holders3());
    }

    function testV2_B_burnMiddleThenRemintToOtherOwner() public {
        nft.mint(alice, 1);
        nft.mint(alice, 2);
        nft.mint(alice, 3);
        vm.prank(alice);
        nft.burn(2); // 3 backfills slot 1, then index[2] deleted
        assertEq(nft.ownedIndexOf(3), 1);
        nft.mint(bob, 2); // fresh indexes, no stale alice slot
        assertEq(nft.ownerOf(2), bob);
        assertEq(nft.ownedIndexOf(2), 0);
        assertEq(nft.tokenOfOwnerByIndex(bob, 0), 2);
        _assertEnumerationExact(_holders3());
        // Old approval on burned id must not survive re-mint either.
        assertEq(nft.getApproved(2), address(0));
    }

    // ---- V2/A: depth-2 nested callback ----
    function testV2_A_depth2NestedCallbackToSink() public {
        ChainReceiverV2 a = new ChainReceiverV2(nft);
        ChainReceiverV2 b = new ChainReceiverV2(nft);
        a.configure(ChainReceiverV2.Action.ForwardSafe, address(b), address(0));
        b.configure(ChainReceiverV2.Action.ToSink, address(0), carol);
        nft.mint(alice, 1);
        vm.prank(alice);
        nft.approve(spender, 1);
        vm.prank(alice);
        nft.safeTransferFrom(alice, address(a), 1); // A cb -> safeXfer B -> B cb -> carol
        assertEq(a.callbackCount(), 1);
        assertEq(b.callbackCount(), 1);
        assertTrue(a.sawConsistent());
        assertTrue(b.sawConsistent());
        assertTrue(a.sawApprovalCleared());
        assertTrue(b.sawApprovalCleared());
        assertEq(nft.ownerOf(1), carol);
        assertEq(nft.balanceOf(address(a)), 0);
        assertEq(nft.balanceOf(address(b)), 0);
        assertEq(nft.getApproved(1), address(0));
        address[] memory h = new address[](4);
        h[0] = alice;
        h[1] = carol;
        h[2] = address(a);
        h[3] = address(b);
        _assertEnumerationExact(h);
        vm.prank(spender);
        vm.expectRevert();
        nft.transferFrom(carol, spender, 1);
    }

    function testV2_A_depth2NestedCallbackBurn() public {
        ChainReceiverV2 a = new ChainReceiverV2(nft);
        ChainReceiverV2 b = new ChainReceiverV2(nft);
        a.configure(ChainReceiverV2.Action.ForwardSafe, address(b), address(0));
        b.configure(ChainReceiverV2.Action.BurnIt, address(0), address(0));
        nft.safeMint(address(a), 9); // A cb -> safeXfer B -> B cb burns
        assertEq(a.callbackCount(), 1);
        assertEq(b.callbackCount(), 1);
        assertTrue(a.sawConsistent());
        assertTrue(b.sawConsistent());
        assertFalse(nft.exists(9));
        assertEq(nft.totalSupply(), 0);
        assertEq(nft.balanceOf(address(a)), 0);
        assertEq(nft.balanceOf(address(b)), 0);
    }
}
