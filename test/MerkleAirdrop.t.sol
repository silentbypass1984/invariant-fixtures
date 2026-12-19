// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @title MerkleAirdrop invariant + characterization suite
/// @notice Single-file, mocks injected. Leaf = double-hash of
///         abi.encode(index, account, amount) (OZ-style second-preimage
///         defense). Internal nodes use commutative (sorted-pair) hashing,
///         odd leaf promoted unchanged. Bitmap by index prevents re-claim
///         and persists across owner root updates. Claim allowed while
///         block.timestamp <= deadline; owner sweep only after deadline.
///
///         Quantifier grading (counterexamples considered first):
///         - "total claimed <= total allocated" only holds for a FIXED root.
///           Owner root update can redirect unclaimed funds; the invariant
///           that survives root updates is conservation:
///           claimed + swept + balance == funded.
///         - "each index at most once" survives root updates because the
///           bitmap is keyed by index, not by leaf: reassigning a claimed
///           index to a different account in a new tree still reverts.
///         - Duplicate (account, amount) allocations at two indices are
///           distinct leaves (index is bound) and both claimable; funding
///           must cover the sum including duplicates.
///         - abi.encodePacked over fixed-size fields (uint256+address+
///           uint256 = 84 bytes) is injective; packed ambiguity needs a
///           dynamic type. Characterized below, not assumed.
///
///         V2 grading (review corrections):
///         - Asset conservation != entitlement conservation. The two are
///           LOGICALLY INDEPENDENT: claimed+swept+balance==funded can
///           hold while the owner rotation rewrites who is entitled to
///           what. Conservation proves no tokens leak; it proves nothing
///           about the original allocation surviving a root update.
///           Entitlement immutability needs a separate mechanism (fixed
///           root / timelock / governance), not an accounting identity.
///         - Per-account cumulative bound across root versions r:
///             C_a <= sum_i max_r m_{r,i}(a)
///           (and C_a <= funded - swept - C_{not a} by conservation).
///           It does NOT imply C_a <= max_r sum_i m_{r,i}(a): one account
///           can collect more than any single tree ever allocated it, by
///           claiming different indices under different versions. What
///           survives rotation is per-INDEX consumption uniqueness, not
///           per-account quota uniqueness. Directed sequence below.
///         - Proof validity is the fold condition fold(L,P)==R, NOT a
///           fixed depth: odd-leaf promotion gives shorter proofs and a
///           single-leaf tree has a legitimately EMPTY proof.
///         - Deadline mutual exclusion is a SAFETY property:
///           (t<=D) and (t>D) cannot both hold, ordering cannot change
///           the predicate. A claim submitted before D being included
///           before D is a LIVENESS property (block inclusion), not
///           asserted here and not guaranteed by the contract.

contract MockERC20 {
    mapping(address => uint256) public balanceOf;
    uint256 public totalSupply;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        require(balanceOf[msg.sender] >= amount, "insufficient");
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

contract MerkleAirdrop {
    MockERC20 public immutable token;
    address public immutable owner;
    uint256 public immutable deadline;
    bytes32 public merkleRoot;
    mapping(uint256 => uint256) private _claimedBitmap;

    event Claimed(uint256 indexed index, address indexed account, uint256 amount);
    event RootUpdated(bytes32 oldRoot, bytes32 newRoot);
    event Swept(address indexed to, uint256 amount);

    constructor(MockERC20 token_, bytes32 root_, uint256 deadline_) {
        token = token_;
        owner = msg.sender;
        merkleRoot = root_;
        deadline = deadline_;
    }

    function isClaimed(uint256 index) public view returns (bool) {
        return (_claimedBitmap[index / 256] >> (index % 256)) & 1 == 1;
    }

    function _setClaimed(uint256 index) internal {
        _claimedBitmap[index / 256] |= (1 << (index % 256));
    }

    /// @notice Double hash: COMPUTATIONAL security, not zero probability.
    ///         The outer hash input here is 32 bytes (inner digest); an
    ///         internal node's preimage is 64 bytes (two child hashes).
    ///         The input domains are disjoint by length, so a leaf equal
    ///         to an internal node L==N would require a hash collision /
    ///         targeted second preimage. Double hashing eliminates the
    ///         STRUCTURAL ambiguity (same-shaped preimages), it does not
    ///         make forgery information-theoretically impossible.
    function leafHash(uint256 index, address account, uint256 amount) public pure returns (bytes32) {
        return keccak256(bytes.concat(keccak256(abi.encode(index, account, amount))));
    }

    function _hashPair(bytes32 a, bytes32 b) internal pure returns (bytes32) {
        return a < b ? keccak256(abi.encodePacked(a, b)) : keccak256(abi.encodePacked(b, a));
    }

    /// @notice Standard condition: fold(leaf, proof) == root. Proof
    ///         LENGTH is not asserted: odd-leaf promotion shortens some
    ///         paths, and a single-leaf tree (root == leaf) verifies
    ///         with an empty proof. Any length that folds to the root
    ///         is valid; any length that does not, is not.
    function verify(bytes32[] calldata proof, bytes32 leaf) public view returns (bool) {
        bytes32 node = leaf;
        for (uint256 i = 0; i < proof.length; i++) {
            node = _hashPair(node, proof[i]);
        }
        return node == merkleRoot;
    }

    /// @notice Anyone may submit; funds always go to `account`.
    function claim(uint256 index, address account, uint256 amount, bytes32[] calldata proof) external {
        require(block.timestamp <= deadline, "claim closed");
        require(!isClaimed(index), "already claimed");
        require(verify(proof, leafHash(index, account, amount)), "invalid proof");
        _setClaimed(index); // effects before interaction
        require(token.transfer(account, amount), "transfer failed");
        emit Claimed(index, account, amount);
    }

    /// @notice Owner may rotate the root before the deadline. Bitmap is NOT
    ///         reset: claimed indices stay claimed under any new tree.
    function setRoot(bytes32 newRoot) external {
        require(msg.sender == owner, "not owner");
        require(block.timestamp <= deadline, "claim closed");
        emit RootUpdated(merkleRoot, newRoot);
        merkleRoot = newRoot;
    }

    function sweep(address to) external {
        require(msg.sender == owner, "not owner");
        require(block.timestamp > deadline, "too early");
        uint256 amount = token.balanceOf(address(this));
        require(token.transfer(to, amount), "transfer failed");
        emit Swept(to, amount);
    }
}

/// @dev Tree builder mirroring the contract: sorted pairs, odd promoted.
abstract contract MerkleTreeHelper {
    function _hashPairH(bytes32 a, bytes32 b) internal pure returns (bytes32) {
        return a < b ? keccak256(abi.encodePacked(a, b)) : keccak256(abi.encodePacked(b, a));
    }

    function _leaf(uint256 index, address account, uint256 amount) internal pure returns (bytes32) {
        return keccak256(bytes.concat(keccak256(abi.encode(index, account, amount))));
    }

    function _nextLevel(bytes32[] memory level) internal pure returns (bytes32[] memory next) {
        uint256 n = level.length;
        next = new bytes32[]((n + 1) / 2);
        for (uint256 i = 0; i < n; i += 2) {
            next[i / 2] = i + 1 < n ? _hashPairH(level[i], level[i + 1]) : level[i];
        }
    }

    function _rootOf(bytes32[] memory leaves) internal pure returns (bytes32) {
        bytes32[] memory level = leaves;
        while (level.length > 1) {
            level = _nextLevel(level);
        }
        return level[0];
    }

    function _proofOf(bytes32[] memory leaves, uint256 index) internal pure returns (bytes32[] memory) {
        bytes32[] memory buf = new bytes32[](32);
        uint256 count = 0;
        bytes32[] memory level = leaves;
        uint256 idx = index;
        while (level.length > 1) {
            if (idx % 2 == 1) {
                buf[count++] = level[idx - 1];
            } else if (idx + 1 < level.length) {
                buf[count++] = level[idx + 1];
            } // odd promoted: no sibling at this level
            level = _nextLevel(level);
            idx /= 2;
        }
        bytes32[] memory proof = new bytes32[](count);
        for (uint256 i = 0; i < count; i++) {
            proof[i] = buf[i];
        }
        return proof;
    }
}

contract MerkleAirdropTest is Test, MerkleTreeHelper {
    uint256 internal constant N = 8;
    uint256 internal constant DEADLINE = 1_000_000;

    MockERC20 internal token;
    MerkleAirdrop internal airdrop;
    address[] internal accounts;
    uint256[] internal amounts;
    bytes32[] internal leaves;
    uint256 internal totalAllocated;

    function setUp() public {
        vm.warp(1000);
        token = new MockERC20();
        for (uint256 i = 0; i < N; i++) {
            address acct = address(uint160(0xA000 + i));
            uint256 amt = (i + 1) * 100 ether;
            accounts.push(acct);
            amounts.push(amt);
            leaves.push(_leaf(i, acct, amt));
            totalAllocated += amt;
        }
        airdrop = new MerkleAirdrop(token, _rootOf(leaves), DEADLINE);
        token.mint(address(airdrop), totalAllocated);
    }

    function _deploy(uint256 n, address[] memory accts, uint256[] memory amts)
        internal
        returns (MerkleAirdrop drop, bytes32[] memory lvs, uint256 total)
    {
        lvs = new bytes32[](n);
        for (uint256 i = 0; i < n; i++) {
            lvs[i] = _leaf(i, accts[i], amts[i]);
            total += amts[i];
        }
        drop = new MerkleAirdrop(token, _rootOf(lvs), DEADLINE);
        token.mint(address(drop), total);
    }

    function test_allEightClaim_totalEqualsAllocated() public {
        for (uint256 i = 0; i < N; i++) {
            airdrop.claim(i, accounts[i], amounts[i], _proofOf(leaves, i));
            assertEq(token.balanceOf(accounts[i]), amounts[i]);
            assertTrue(airdrop.isClaimed(i));
        }
        assertEq(token.balanceOf(address(airdrop)), 0);
    }

    function test_oddLeafCount_fiveLeavesAllClaim() public {
        address[] memory accts = new address[](5);
        uint256[] memory amts = new uint256[](5);
        for (uint256 i = 0; i < 5; i++) {
            accts[i] = address(uint160(0xB000 + i));
            amts[i] = (i + 1) * 10 ether;
        }
        (MerkleAirdrop drop, bytes32[] memory lvs, uint256 total) = _deploy(5, accts, amts);
        for (uint256 i = 0; i < 5; i++) {
            drop.claim(i, accts[i], amts[i], _proofOf(lvs, i));
        }
        assertEq(token.balanceOf(address(drop)), 0);
        assertEq(total, 150 ether);
    }

    function test_singleLeaf_emptyProofValid() public {
        address[] memory accts = new address[](1);
        uint256[] memory amts = new uint256[](1);
        accts[0] = address(0xC001);
        amts[0] = 42 ether;
        (MerkleAirdrop drop,,) = _deploy(1, accts, amts);
        drop.claim(0, accts[0], 42 ether, new bytes32[](0));
        assertEq(token.balanceOf(accts[0]), 42 ether);
    }

    function test_duplicateAccountAmount_distinctIndicesBothClaim() public {
        address[] memory accts = new address[](2);
        uint256[] memory amts = new uint256[](2);
        accts[0] = accts[1] = address(0xD001);
        amts[0] = amts[1] = 77 ether;
        (MerkleAirdrop drop, bytes32[] memory lvs,) = _deploy(2, accts, amts);
        assertTrue(lvs[0] != lvs[1], "index binding must separate leaves");
        drop.claim(0, accts[0], 77 ether, _proofOf(lvs, 0));
        drop.claim(1, accts[1], 77 ether, _proofOf(lvs, 1));
        assertEq(token.balanceOf(address(0xD001)), 154 ether);
    }

    function test_thirdPartyCaller_fundsGoToAccount() public {
        vm.prank(address(0xE001));
        airdrop.claim(3, accounts[3], amounts[3], _proofOf(leaves, 3));
        assertEq(token.balanceOf(accounts[3]), amounts[3]);
        assertEq(token.balanceOf(address(0xE001)), 0);
    }

    function test_zeroAmountLeaf_marksBitmapTransfersZero() public {
        address[] memory accts = new address[](1);
        uint256[] memory amts = new uint256[](1);
        accts[0] = address(0xC002);
        amts[0] = 0;
        (MerkleAirdrop drop,,) = _deploy(1, accts, amts);
        drop.claim(0, accts[0], 0, new bytes32[](0));
        assertTrue(drop.isClaimed(0));
        assertEq(token.balanceOf(accts[0]), 0);
    }

    function test_doubleClaimReverts() public {
        airdrop.claim(0, accounts[0], amounts[0], _proofOf(leaves, 0));
        vm.expectRevert(bytes("already claimed"));
        airdrop.claim(0, accounts[0], amounts[0], _proofOf(leaves, 0));
    }

    function test_sameIndexDifferentAccountReverts() public {
        vm.expectRevert(bytes("invalid proof"));
        airdrop.claim(0, accounts[1], amounts[0], _proofOf(leaves, 0));
    }

    function test_mutatedAmountReverts() public {
        vm.expectRevert(bytes("invalid proof"));
        airdrop.claim(0, accounts[0], amounts[0] + 1, _proofOf(leaves, 0));
    }

    function test_proofOfOtherIndexReverts() public {
        vm.expectRevert(bytes("invalid proof"));
        airdrop.claim(0, accounts[0], amounts[0], _proofOf(leaves, 1));
    }

    /// @notice These revert because fold(L,P) != R, not because the
    ///         length is abnormal per se (see odd-promotion short proof
    ///         and single-leaf empty proof, both valid).
    function test_abnormalProofLengthsRevert() public {
        bytes32[] memory proof = _proofOf(leaves, 0);
        vm.expectRevert(bytes("invalid proof"));
        airdrop.claim(0, accounts[0], amounts[0], new bytes32[](0));
        bytes32[] memory trunc = new bytes32[](proof.length - 1);
        for (uint256 i = 0; i < trunc.length; i++) {
            trunc[i] = proof[i];
        }
        vm.expectRevert(bytes("invalid proof"));
        airdrop.claim(0, accounts[0], amounts[0], trunc);
        bytes32[] memory ext = new bytes32[](proof.length + 1);
        for (uint256 i = 0; i < proof.length; i++) {
            ext[i] = proof[i];
        }
        ext[proof.length] = bytes32(uint256(0xdead));
        vm.expectRevert(bytes("invalid proof"));
        airdrop.claim(0, accounts[0], amounts[0], ext);
    }

    function testFuzz_forgedClaimNeverSucceeds(uint256 idxSeed, uint256 amtDelta, address fakeAcct, bytes32 junk)
        public
    {
        uint256 i = bound(idxSeed, 0, N - 1);
        bytes32[] memory proof = _proofOf(leaves, i);
        if (proof.length > 0) proof[0] = junk;
        vm.expectRevert();
        airdrop.claim(i, fakeAcct, amounts[i] + bound(amtDelta, 1, 1e24), proof);
        assertFalse(airdrop.isClaimed(i));
    }

    function test_secondPreimage_internalNodeAsLeafFails() public {
        bytes32 node01 = _hashPairH(leaves[0], leaves[1]);
        bytes32[] memory shortProof = new bytes32[](2);
        shortProof[0] = _hashPairH(leaves[2], leaves[3]);
        shortProof[1] = _hashPairH(_hashPairH(leaves[4], leaves[5]), _hashPairH(leaves[6], leaves[7]));
        assertTrue(airdrop.verify(shortProof, node01), "node itself verifies with short proof");
        assertTrue(airdrop.leafHash(0, accounts[0], amounts[0]) != node01);
        vm.expectRevert(bytes("invalid proof"));
        airdrop.claim(0, accounts[0], amounts[0], shortProof);
    }

    function test_packedEncoding_fixedSizeInjective_dynamicAmbiguous() public pure {
        assertEq(
            keccak256(abi.encodePacked("ab", "c")), keccak256(abi.encodePacked("a", "bc")), "packed dynamic collision"
        );
        bytes memory p1 = abi.encodePacked(uint256(1), address(0xA000), uint256(100));
        bytes memory p2 = abi.encodePacked(uint256(1), address(0xA000), uint256(101));
        assertEq(p1.length, 84);
        assertTrue(keccak256(p1) != keccak256(p2));
    }

    function testFuzz_packedLeafPreimageInjective(
        uint256 i1,
        address a1,
        uint256 m1,
        uint256 i2,
        address a2,
        uint256 m2
    ) public pure {
        vm.assume(i1 != i2 || a1 != a2 || m1 != m2);
        assertTrue(
            keccak256(abi.encodePacked(i1, a1, m1)) != keccak256(abi.encodePacked(i2, a2, m2)),
            "packed fixed-size preimage must be injective (hash collision aside)"
        );
    }

    /// @notice Safety: (t<=D) claim and (t>D) sweep predicates are
    ///         mutually exclusive at every t; tx ordering cannot change
    ///         that. Liveness (a claim sent before D lands before D) is
    ///         a block-inclusion property, NOT asserted here.
    function test_deadlineBoundary_claimAtDeadlineSweepAfter() public {
        vm.warp(DEADLINE);
        airdrop.claim(0, accounts[0], amounts[0], _proofOf(leaves, 0));
        vm.expectRevert(bytes("too early"));
        airdrop.sweep(address(this));
        vm.warp(DEADLINE + 1);
        vm.expectRevert(bytes("claim closed"));
        airdrop.claim(1, accounts[1], amounts[1], _proofOf(leaves, 1));
        uint256 before = token.balanceOf(address(this));
        airdrop.sweep(address(this));
        uint256 swept = token.balanceOf(address(this)) - before;
        assertEq(amounts[0] + swept + token.balanceOf(address(airdrop)), totalAllocated);
    }

    function test_sweepNonOwnerReverts() public {
        vm.warp(DEADLINE + 1);
        vm.prank(address(0xE002));
        vm.expectRevert(bytes("not owner"));
        airdrop.sweep(address(0xE002));
    }

    function test_underfundedClaimReverts_bitmapNotSet_topUpThenClaim() public {
        bytes32[] memory lvs = new bytes32[](1);
        lvs[0] = _leaf(0, address(0xC003), 500 ether);
        MerkleAirdrop drop = new MerkleAirdrop(token, _rootOf(lvs), DEADLINE);
        token.mint(address(drop), 100 ether);
        vm.expectRevert(bytes("insufficient"));
        drop.claim(0, address(0xC003), 500 ether, new bytes32[](0));
        assertFalse(drop.isClaimed(0), "revert must roll back bitmap");
        token.mint(address(drop), 400 ether);
        drop.claim(0, address(0xC003), 500 ether, new bytes32[](0));
        assertEq(token.balanceOf(address(0xC003)), 500 ether);
    }

    /// @notice Directed cross-version sequence: cumulative per-account
    ///         claim EXCEEDS every single tree's allocation to that
    ///         account, while respecting C_a <= sum_i max_r m_{r,i}(a).
    ///         v1: idx0->A 100, idx1->B 100 (A total 100).
    ///         v2: idx0->A 100, idx1->A 100 (A total 100).
    ///         A claims idx0 under v1, then idx1 under v2: C_A = 200
    ///         > max_r sum_i m_{r,i}(A) = 100, and == sum_i max_r = 200.
    ///         Per-index uniqueness held throughout; per-account quota
    ///         uniqueness did not exist to begin with.
    function test_crossVersion_accountExceedsSingleTreeQuota() public {
        address acctA = address(0xA001);
        address acctB = address(0xB001);
        bytes32[] memory v1 = new bytes32[](2);
        v1[0] = _leaf(0, acctA, 100 ether);
        v1[1] = _leaf(1, acctB, 100 ether);
        MerkleAirdrop drop = new MerkleAirdrop(token, _rootOf(v1), DEADLINE);
        token.mint(address(drop), 200 ether);
        drop.claim(0, acctA, 100 ether, _proofOf(v1, 0));
        bytes32[] memory v2 = new bytes32[](2);
        v2[0] = _leaf(0, acctA, 100 ether);
        v2[1] = _leaf(1, acctA, 100 ether);
        drop.setRoot(_rootOf(v2));
        drop.claim(1, acctA, 100 ether, _proofOf(v2, 1));
        uint256 cumulativeA = token.balanceOf(acctA);
        assertEq(cumulativeA, 200 ether);
        assertGt(cumulativeA, 100 ether, "exceeds any single tree allocation to A");
        // Bound that DOES hold: sum over indices of per-version max.
        uint256 boundSumMax = 100 ether + 100 ether;
        assertLe(cumulativeA, boundSumMax, "C_a <= sum_i max_r m_{r,i}(a)");
        assertEq(token.balanceOf(acctB), 0, "B entitlement rewritten by rotation");
        assertEq(token.balanceOf(address(drop)), 0, "asset conservation still exact");
    }

    /// @notice Odd promotion: proof shorter than ceil(log2(n)) is valid
    ///         iff it folds to the root. 5 leaves, promoted leaf idx4
    ///         has proof length 1 (< 3) and claims successfully.
    function test_oddPromotion_shortProofFoldsToRoot() public {
        address[] memory accts = new address[](5);
        uint256[] memory amts = new uint256[](5);
        for (uint256 i = 0; i < 5; i++) {
            accts[i] = address(uint160(0xB100 + i));
            amts[i] = (i + 1) * 10 ether;
        }
        (MerkleAirdrop drop, bytes32[] memory lvs,) = _deploy(5, accts, amts);
        bytes32[] memory proof = _proofOf(lvs, 4);
        assertEq(proof.length, 1, "promoted leaf: short path, not fixed depth");
        drop.claim(4, accts[4], amts[4], proof);
        assertEq(token.balanceOf(accts[4]), amts[4]);
    }

    function test_rootUpdate_oldProofReverts_bitmapPersists() public {
        airdrop.claim(0, accounts[0], amounts[0], _proofOf(leaves, 0));
        bytes32[] memory leaves2 = new bytes32[](N);
        for (uint256 i = 0; i < N; i++) {
            address acct = i == 0 ? address(0xF001) : accounts[i];
            leaves2[i] = _leaf(i, acct, amounts[i]);
        }
        airdrop.setRoot(_rootOf(leaves2));
        vm.expectRevert(bytes("invalid proof"));
        airdrop.claim(1, accounts[1], amounts[1], _proofOf(leaves, 1));
        vm.expectRevert(bytes("already claimed"));
        airdrop.claim(0, address(0xF001), amounts[0], _proofOf(leaves2, 0));
        airdrop.claim(1, accounts[1], amounts[1], _proofOf(leaves2, 1));
        assertEq(token.balanceOf(accounts[1]), amounts[1]);
    }

    function test_setRootNonOwnerAndAfterDeadlineRevert() public {
        vm.prank(address(0xE003));
        vm.expectRevert(bytes("not owner"));
        airdrop.setRoot(bytes32(uint256(1)));
        vm.warp(DEADLINE + 1);
        vm.expectRevert(bytes("claim closed"));
        airdrop.setRoot(bytes32(uint256(1)));
    }
}

contract MerkleAirdropHandler is Test, MerkleTreeHelper {
    uint256 internal constant N = 8;

    MockERC20 public token;
    MerkleAirdrop public airdrop;
    address[] public accounts;
    uint256[] public amounts;
    bytes32[] public leaves;
    bytes32[] public altLeaves;
    uint256 public funded;
    bool public altRootActive;

    uint256 public ghostClaimed;
    uint256 public ghostSwept;
    /// @dev Cross-version ghost: cumulative claimed per account C_a, and
    ///      per-index max allocation over versions INSTALLED SO FAR
    ///      (max_r m_{r,i}(accounts[i])); alt version doubles amounts.
    mapping(address => uint256) public ghostClaimedByAccount;
    mapping(uint256 => uint256) public ghostMaxPerIndex;
    mapping(uint256 => uint256) public ghostClaimCount;
    bool public ghostForgedSucceeded;
    bool public ghostDoubleClaimSucceeded;

    constructor(MockERC20 token_, bytes32 root_, uint256 deadline_, uint256 funded_) {
        token = token_;
        airdrop = new MerkleAirdrop(token_, root_, deadline_); // handler is owner
        funded = funded_;
        for (uint256 i = 0; i < N; i++) {
            address acct = address(uint160(0xA000 + i));
            uint256 amt = (i + 1) * 100 ether;
            accounts.push(acct);
            amounts.push(amt);
            leaves.push(_leaf(i, acct, amt));
            altLeaves.push(_leaf(i, acct, amt * 2));
            ghostMaxPerIndex[i] = amt; // only v1 installed so far
        }
    }

    function _activeLeaves() internal view returns (bytes32[] memory) {
        return altRootActive ? altLeaves : leaves;
    }

    function _activeAmount(uint256 i) internal view returns (uint256) {
        return altRootActive ? amounts[i] * 2 : amounts[i];
    }

    function claimValid(uint256 idxSeed) external {
        uint256 i = bound(idxSeed, 0, N - 1);
        uint256 amt = _activeAmount(i);
        try airdrop.claim(i, accounts[i], amt, _proofOf(_activeLeaves(), i)) {
            ghostClaimed += amt;
            ghostClaimedByAccount[accounts[i]] += amt;
            ghostClaimCount[i]++;
            if (ghostClaimCount[i] > 1) ghostDoubleClaimSucceeded = true;
        } catch {}
    }

    function claimForged(uint256 idxSeed, uint256 mode, bytes32 junk) external {
        uint256 i = bound(idxSeed, 0, N - 1);
        bytes32[] memory proof = _proofOf(_activeLeaves(), i);
        uint256 m = mode % 3;
        address acct = accounts[i];
        uint256 amt = _activeAmount(i);
        if (m == 0) amt += 1;
        if (m == 1) acct = address(0xBAD0);
        if (m == 2 && proof.length > 0) proof[0] = junk;
        try airdrop.claim(i, acct, amt, proof) {
            if (!(m == 2 && junk == _proofOf(_activeLeaves(), i)[0])) {
                ghostForgedSucceeded = true;
            }
            ghostClaimed += amt;
            ghostClaimedByAccount[acct] += amt;
            ghostClaimCount[i]++;
        } catch {}
    }

    function toggleRoot() external {
        bytes32 newRoot = _rootOf(altRootActive ? leaves : altLeaves);
        try airdrop.setRoot(newRoot) {
            altRootActive = !altRootActive;
            if (altRootActive) {
                // New version installed: widen per-index max (monotone).
                for (uint256 i = 0; i < N; i++) {
                    if (amounts[i] * 2 > ghostMaxPerIndex[i]) {
                        ghostMaxPerIndex[i] = amounts[i] * 2;
                    }
                }
            }
        } catch {}
    }

    function warp(uint256 dt) external {
        vm.warp(block.timestamp + bound(dt, 0, 200_000));
    }

    function sweep() external {
        uint256 balBefore = token.balanceOf(address(airdrop));
        try airdrop.sweep(address(this)) {
            ghostSwept += balBefore;
        } catch {}
    }
}

contract MerkleAirdropInvariantTest is StdInvariant, Test, MerkleTreeHelper {
    uint256 internal constant N = 8;
    uint256 internal constant DEADLINE = 1_000_000;

    MockERC20 internal token;
    MerkleAirdrop internal airdrop;
    MerkleAirdropHandler internal handler;
    uint256 internal funded;

    function setUp() public {
        vm.warp(1000);
        token = new MockERC20();
        bytes32[] memory lvs = new bytes32[](N);
        for (uint256 i = 0; i < N; i++) {
            uint256 amt = (i + 1) * 100 ether;
            lvs[i] = _leaf(i, address(uint160(0xA000 + i)), amt);
            funded += amt;
        }
        handler = new MerkleAirdropHandler(token, _rootOf(lvs), DEADLINE, funded);
        airdrop = handler.airdrop();
        token.mint(address(airdrop), funded);
        targetContract(address(handler));
    }

    function invariant_conservation_claimedPlusSweptPlusBalance() public view {
        assertEq(
            handler.ghostClaimed() + handler.ghostSwept() + token.balanceOf(address(airdrop)),
            funded,
            "claimed+swept+balance must equal funded under any root"
        );
    }

    function invariant_eachIndexAtMostOnce() public view {
        for (uint256 i = 0; i < N; i++) {
            assertLe(handler.ghostClaimCount(i), 1, "index claimed more than once");
        }
        assertFalse(handler.ghostDoubleClaimSucceeded());
    }

    function invariant_forgedNeverSucceeds() public view {
        assertFalse(handler.ghostForgedSucceeded(), "forged claim succeeded");
    }

    /// @notice C_a <= sum_i max_r m_{r,i}(a) over installed versions.
    ///         Each index pays accounts[i] only, so the sum for
    ///         accounts[j] collapses to ghostMaxPerIndex[j]; the general
    ///         form is what the directed cross-version test exercises
    ///         when one account owns different indices per version.
    ///         NOTE: no per-account single-tree quota is asserted --
    ///         it is false across versions (see directed test).
    function invariant_accountCumulativeBound() public view {
        for (uint256 j = 0; j < N; j++) {
            assertLe(
                handler.ghostClaimedByAccount(handler.accounts(j)),
                handler.ghostMaxPerIndex(j),
                "C_a exceeds sum_i max_r m_{r,i}(a)"
            );
        }
        assertEq(handler.ghostClaimedByAccount(address(0xBAD0)), 0, "forged account paid");
    }

    function invariant_bitmapMonotone_matchesGhost() public view {
        for (uint256 i = 0; i < N; i++) {
            assertEq(airdrop.isClaimed(i), handler.ghostClaimCount(i) == 1, "bitmap/ghost mismatch");
        }
    }
}
