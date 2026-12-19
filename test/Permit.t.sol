// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";
import {Vm} from "forge-std/Vm.sol";

// Minimal ERC20 + EIP-2612 permit with EIP-712 domain separation, one file.
// Semantics mirror OZ ERC20Permit / EIP712 as closely as a mock can:
//   - DOMAIN_SEPARATOR binds (name, version, chainId, verifyingContract).
//   - permit digest = keccak256("\x19\x01" || DS || structHash), structHash
//     binds (owner, spender, value, nonce, deadline).
//   - nonce is per-owner, strictly sequential, consumed only on success
//     (a reverting permit burns nothing: the increment rolls back with it).
//   - deadline is inclusive: block.timestamp == deadline still succeeds.
// Two constructor flags build the counterexample variants on purpose:
//   - enforceLowS=false: raw ecrecover accepts the malleated twin
//     (r, n - s, v ^ 1). The nonce still lets only ONE of the pair land.
//   - cacheDomain=true: DOMAIN_SEPARATOR frozen at deploy (immutable).
//     After a chainId change (fork) old signatures keep verifying:
//     that is the fork-replay hole the OZ chainId-check cache closes.
// @dev Quantifier notes, stated before the tests so nobody over-reads them:
//      - "Signature usable once" = per (owner, nonce) on THIS contract on
//        THIS chainId. It says nothing across forks if the separator is
//        cached, nor across two deployments if verifyingContract were
//        omitted from the domain (it is not omitted here; tested).
//      - "Permit sets allowance" = overwrite, not add. A front-runner can
//        land your permit first; the allowance ends up exactly as signed,
//        but your own bundled transaction then reverts on nonce mismatch.
//        Permit is a public bearer instrument until consumed.
//      - owner must be an EOA with a key. A contract owner can never
//        permit (no EIP-1271 here); that is a liveness limit, not a hole.

// V2 (post-review, 2026-12-17): four finding-driven additions.
//   A. Front-run residual: permit signs authorization, not action intent.
//      A front-run landing leaves the FULL signed allowance in place,
//      past the deadline, spendable by the spender until spent or
//      overwritten by the owner. Atomicity does not cross transactions.
//   B. Cross-instance domain reuse: one signature lands on BOTH instances
//      sharing a DOMAIN_SEPARATOR (independent nonces). Root cause is
//      domain reuse, not malleability: enforced low-s does not stop the
//      ORIGINAL signature double-landing.
//   C. OZ separator rebuild binds only the CURRENT chainId, not fork
//      history/genesis/deployment generation: chainId 1->2->1 restores
//      the original separator and revives an unconsumed old signature.
//      Consumed-before-fork stays dead (nonce), expired stays dead.
//   D. Timestamp wording corrected: on PoS mainnet the 12s figure is the
//      SLOT LENGTH, not a free timestamp-manipulation range. Even on an
//      abstract +-12s chain the extra inclusion window is at most 12s,
//      but allowance left by a boundary success is NOT bounded by 12s.
//      Non-burning nonce widens in-window retries, never validity.

uint256 constant SECP256K1_N_V2 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141;
uint256 constant SECP256K1_N_V2_HALF_V2 = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0;

contract MockPermitTokenV2 {
    string public name = "Mock Permit Token";
    string public symbol = "MPT";
    uint8 public decimals = 18;
    uint256 public totalSupply;

    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    mapping(address => uint256) public nonces;

    bytes32 public constant PERMIT_TYPEHASH =
        keccak256("Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)");
    bytes32 public constant DOMAIN_TYPEHASH =
        keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");
    bytes32 private immutable _nameHash;
    bytes32 private immutable _versionHash;
    bytes32 private immutable _cachedSeparator;
    uint256 private immutable _cachedChainId;
    bool public immutable enforceLowS;
    bool public immutable cacheDomain;
    /// @notice V2: if nonzero, the domain separator binds THIS address as
    ///         verifyingContract instead of address(this). Two instances
    ///         sharing an override share one DOMAIN_SEPARATOR with fully
    ///         independent nonce/allowance state: the domain-reuse model
    ///         behind finding B (proxy/clone/omitted-verifyingContract).
    address public immutable domainOverride;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    error ExpiredDeadline(uint256 deadline);
    error InvalidSignature();
    error InvalidS();
    error InsufficientBalance();
    error InsufficientAllowance();

    constructor(bool enforceLowS_, bool cacheDomain_, address domainOverride_) {
        enforceLowS = enforceLowS_;
        cacheDomain = cacheDomain_;
        domainOverride = domainOverride_;
        _nameHash = keccak256(bytes(name));
        _versionHash = keccak256(bytes("1"));
        _cachedChainId = block.chainid;
        _cachedSeparator = _buildSeparator(block.chainid);
    }

    function _buildSeparator(uint256 chainId) internal view returns (bytes32) {
        address vc = domainOverride == address(0) ? address(this) : domainOverride;
        return keccak256(abi.encode(DOMAIN_TYPEHASH, _nameHash, _versionHash, chainId, vc));
    }

    /// @notice OZ-style: cached separator is reused only while chainId is
    ///         unchanged; a fork forces a rebuild. cacheDomain=true skips
    ///         the chainId check entirely (the vulnerable variant).
    function DOMAIN_SEPARATOR() public view returns (bytes32) {
        if (cacheDomain || block.chainid == _cachedChainId) {
            return _cachedSeparator;
        }
        return _buildSeparator(block.chainid);
    }

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
        emit Transfer(address(0), to, amount);
    }

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        _move(msg.sender, to, value);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) {
            if (allowed < value) revert InsufficientAllowance();
            allowance[from][msg.sender] = allowed - value;
        }
        _move(from, to, value);
        return true;
    }

    function _move(address from, address to, uint256 value) internal {
        if (balanceOf[from] < value) revert InsufficientBalance();
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
    }

    function permit(address owner, address spender, uint256 value, uint256 deadline, uint8 v, bytes32 r, bytes32 s)
        external
    {
        if (block.timestamp > deadline) revert ExpiredDeadline(deadline);
        if (enforceLowS && uint256(s) > SECP256K1_N_V2_HALF_V2) revert InvalidS();
        if (v != 27 && v != 28) revert InvalidSignature();
        bytes32 structHash = keccak256(abi.encode(PERMIT_TYPEHASH, owner, spender, value, nonces[owner], deadline));
        bytes32 digest = keccak256(abi.encodePacked("\x19\x01", DOMAIN_SEPARATOR(), structHash));
        address signer = ecrecover(digest, v, r, s);
        if (signer == address(0) || signer != owner) revert InvalidSignature();
        nonces[owner]++;
        allowance[owner][spender] = value;
        emit Approval(owner, spender, value);
    }
}

/// @notice Invariant handler: 3 key-holding owners x 2 spenders. Every
///         action mirrors ghost state; replay/expired attempts must never
///         succeed, counted separately so a silent success fails loudly.
contract PermitHandlerV2 is Test {
    MockPermitTokenV2 public token;
    uint256[3] public pks = [uint256(0xA11CE), uint256(0xB0B), uint256(0xCAFE)];
    address[3] public owners;
    address[2] public spenders = [address(0x5001), address(0x5002)];

    mapping(address => uint256) public ghostPermitSuccess;
    mapping(address => mapping(address => uint256)) public ghostAllowance;
    uint256 public ghostReplaySuccess;
    uint256 public ghostExpiredSuccess;

    // Last landed signature per owner, for replay attempts.
    struct Sig {
        address spender;
        uint256 value;
        uint256 deadline;
        uint8 v;
        bytes32 r;
        bytes32 s;
        bool set;
    }
    mapping(address => Sig) public lastSig;

    constructor(MockPermitTokenV2 token_) {
        token = token_;
        for (uint256 i = 0; i < 3; i++) {
            owners[i] = vm.addr(pks[i]);
            token.mint(owners[i], 1_000_000 ether);
        }
    }

    function _digest(address owner, address spender, uint256 value, uint256 deadline) internal view returns (bytes32) {
        bytes32 structHash =
            keccak256(abi.encode(token.PERMIT_TYPEHASH(), owner, spender, value, token.nonces(owner), deadline));
        return keccak256(abi.encodePacked("\x19\x01", token.DOMAIN_SEPARATOR(), structHash));
    }

    function permitValid(uint256 ownerSeed, uint256 spenderSeed, uint256 value) external {
        uint256 i = ownerSeed % 3;
        address owner = owners[i];
        address spender = spenders[spenderSeed % 2];
        value = bound(value, 0, 1_000_000 ether);
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(pks[i], _digest(owner, spender, value, deadline));
        token.permit(owner, spender, value, deadline, v, r, s);
        ghostPermitSuccess[owner]++;
        ghostAllowance[owner][spender] = value;
        lastSig[owner] = Sig(spender, value, deadline, v, r, s, true);
    }

    function permitReplay(uint256 ownerSeed) external {
        address owner = owners[ownerSeed % 3];
        Sig memory sig = lastSig[owner];
        if (!sig.set) return;
        try token.permit(owner, sig.spender, sig.value, sig.deadline, sig.v, sig.r, sig.s) {
            ghostReplaySuccess++;
        } catch {}
    }

    function permitExpired(uint256 ownerSeed, uint256 value) external {
        uint256 i = ownerSeed % 3;
        address owner = owners[i];
        address spender = spenders[0];
        value = bound(value, 0, 1_000_000 ether);
        uint256 deadline = block.timestamp > 0 ? block.timestamp - 1 : 0;
        if (deadline >= block.timestamp) return; // timestamp 0 edge
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(pks[i], _digest(owner, spender, value, deadline));
        try token.permit(owner, spender, value, deadline, v, r, s) {
            ghostExpiredSuccess++;
        } catch {}
    }

    function approve(uint256 ownerSeed, uint256 spenderSeed, uint256 value) external {
        address owner = owners[ownerSeed % 3];
        address spender = spenders[spenderSeed % 2];
        value = bound(value, 0, 1_000_000 ether);
        vm.prank(owner);
        token.approve(spender, value);
        ghostAllowance[owner][spender] = value;
    }

    function spend(uint256 ownerSeed, uint256 spenderSeed, uint256 value) external {
        address owner = owners[ownerSeed % 3];
        address spender = spenders[spenderSeed % 2];
        uint256 allowed = ghostAllowance[owner][spender];
        uint256 bal = token.balanceOf(owner);
        uint256 cap = allowed < bal ? allowed : bal;
        value = bound(value, 0, cap);
        vm.prank(spender);
        token.transferFrom(owner, spender, value);
        ghostAllowance[owner][spender] = allowed - value;
    }

    function warp(uint256 secs) external {
        vm.warp(block.timestamp + bound(secs, 0, 1 hours));
    }
}

contract PermitInvariantV2Test is StdInvariant, Test {
    MockPermitTokenV2 internal token; // enforceLowS, OZ-style separator
    MockPermitTokenV2 internal laxS; // no low-s check
    MockPermitTokenV2 internal cached; // frozen separator (fork-vulnerable)
    PermitHandlerV2 internal handler;

    uint256 internal constant PK = 0x5EED;
    address internal owner;
    address internal spender = address(0x5001);
    address internal relayer = address(0xBE1A7);

    function setUp() public {
        token = new MockPermitTokenV2(true, false, address(0));
        laxS = new MockPermitTokenV2(false, false, address(0));
        cached = new MockPermitTokenV2(true, true, address(0));
        owner = vm.addr(PK);
        token.mint(owner, 1_000_000 ether);
        laxS.mint(owner, 1_000_000 ether);
        cached.mint(owner, 1_000_000 ether);
        vm.warp(1_700_000_000);

        handler = new PermitHandlerV2(token);
        bytes4[] memory selectors = new bytes4[](6);
        selectors[0] = PermitHandlerV2.permitValid.selector;
        selectors[1] = PermitHandlerV2.permitReplay.selector;
        selectors[2] = PermitHandlerV2.permitExpired.selector;
        selectors[3] = PermitHandlerV2.approve.selector;
        selectors[4] = PermitHandlerV2.spend.selector;
        selectors[5] = PermitHandlerV2.warp.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
        targetContract(address(handler));
    }

    function _sign(
        MockPermitTokenV2 t,
        uint256 pk,
        address o,
        address sp,
        uint256 value,
        uint256 nonce,
        uint256 deadline
    ) internal view returns (uint8 v, bytes32 r, bytes32 s) {
        bytes32 structHash = keccak256(abi.encode(t.PERMIT_TYPEHASH(), o, sp, value, nonce, deadline));
        bytes32 digest = keccak256(abi.encodePacked("\x19\x01", t.DOMAIN_SEPARATOR(), structHash));
        (v, r, s) = vm.sign(pk, digest);
    }

    // ---------- directed ----------

    function test_permitHappyPathExactAllowance() public {
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 123 ether, 0, deadline);
        vm.prank(relayer); // anyone may relay
        token.permit(owner, spender, 123 ether, deadline, v, r, s);
        assertEq(token.allowance(owner, spender), 123 ether);
        assertEq(token.nonces(owner), 1);
        vm.prank(spender);
        token.transferFrom(owner, spender, 23 ether);
        assertEq(token.allowance(owner, spender), 100 ether);
    }

    function test_replayReverts() public {
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        token.permit(owner, spender, 1 ether, deadline, v, r, s);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 1 ether, deadline, v, r, s);
        assertEq(token.nonces(owner), 1);
    }

    function test_deadlineInclusiveBoundary() public {
        uint256 deadline = block.timestamp; // == now: still valid
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        token.permit(owner, spender, 1 ether, deadline, v, r, s);
        assertEq(token.allowance(owner, spender), 1 ether);

        uint256 past = block.timestamp - 1;
        (v, r, s) = _sign(token, PK, owner, spender, 2 ether, 1, past);
        vm.expectRevert(abi.encodeWithSelector(MockPermitTokenV2.ExpiredDeadline.selector, past));
        token.permit(owner, spender, 2 ether, past, v, r, s);
        // Failed permit burned no nonce: a fresh sig on nonce 1 still lands.
        assertEq(token.nonces(owner), 1);
        uint256 later = block.timestamp + 1 days;
        (v, r, s) = _sign(token, PK, owner, spender, 2 ether, 1, later);
        token.permit(owner, spender, 2 ether, later, v, r, s);
        assertEq(token.allowance(owner, spender), 2 ether);
    }

    function test_tamperSpenderOrValueReverts() public {
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, address(0xBAD), 1 ether, deadline, v, r, s);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 2 ether, deadline, v, r, s);
    }

    function test_malleatedTwinLowS() public {
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        uint8 vTwin = v == 27 ? 28 : 27;
        bytes32 sTwin = bytes32(SECP256K1_N_V2 - uint256(s));
        // Main token: high-s twin rejected outright.
        vm.expectRevert(MockPermitTokenV2.InvalidS.selector);
        token.permit(owner, spender, 1 ether, deadline, vTwin, r, sTwin);
        // Lax variant: twin is a valid second signature for the same nonce,
        // but only one of the pair can ever land. (Signed under laxS domain.)
        (v, r, s) = _sign(laxS, PK, owner, spender, 1 ether, 0, deadline);
        vTwin = v == 27 ? 28 : 27;
        sTwin = bytes32(SECP256K1_N_V2 - uint256(s));
        laxS.permit(owner, spender, 1 ether, deadline, vTwin, r, sTwin);
        assertEq(laxS.allowance(owner, spender), 1 ether);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        laxS.permit(owner, spender, 1 ether, deadline, v, r, s);
    }

    function test_badVAndZeroSignerRevert() public {
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 1 ether, deadline, 26, r, s);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 1 ether, deadline, 29, r, s);
        // r = s = 0 makes ecrecover return address(0): must not match owner,
        // and owner = address(0) must not slip through the zero signer.
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 1 ether, deadline, 27, bytes32(0), bytes32(0));
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(address(0), spender, 1 ether, deadline, 27, bytes32(0), bytes32(0));
        assertEq(v == 27 || v == 28, true);
    }

    function test_chainIdChangeKillsOldSig_OZStyle() public {
        uint256 deadline = block.timestamp + 1 days;
        bytes32 sepBefore = token.DOMAIN_SEPARATOR();
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        vm.chainId(999_999); // fork
        assertTrue(token.DOMAIN_SEPARATOR() != sepBefore);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 1 ether, deadline, v, r, s);
        // Re-signing under the new domain works; nonce untouched by failure.
        (v, r, s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        token.permit(owner, spender, 1 ether, deadline, v, r, s);
        assertEq(token.allowance(owner, spender), 1 ether);
    }

    function test_chainIdChangeCachedSeparatorForkReplay() public {
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(cached, PK, owner, spender, 1 ether, 0, deadline);
        vm.chainId(999_999); // fork: separator frozen, sig still verifies
        cached.permit(owner, spender, 1 ether, deadline, v, r, s);
        assertEq(cached.allowance(owner, spender), 1 ether);
    }

    function test_nonceSkipReverts() public {
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 1, deadline); // nonce 1, current 0
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 1 ether, deadline, v, r, s);
    }

    function test_contractOwnerCanNeverPermit() public {
        address contractOwner = address(token); // no private key exists
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, contractOwner, spender, 1 ether, 0, deadline);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(contractOwner, spender, 1 ether, deadline, v, r, s);
    }

    function test_permitOverwritesNotAdds() public {
        vm.prank(owner);
        token.approve(spender, 500 ether);
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 7 ether, 0, deadline);
        token.permit(owner, spender, 7 ether, deadline, v, r, s);
        assertEq(token.allowance(owner, spender), 7 ether);
    }

    function test_crossDeploymentSigFails() public {
        // Same name/version/chainId, different verifyingContract.
        MockPermitTokenV2 other = new MockPermitTokenV2(true, false, address(0));
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        other.permit(owner, spender, 1 ether, deadline, v, r, s);
    }

    function test_frontRunPermitGriefing() public {
        // Attacker lands the victim's permit first: allowance is exactly as
        // signed (no theft), but the victim's own submission now reverts.
        // Bundled permit+action flows must tolerate already-consumed nonce.
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 1 ether, 0, deadline);
        vm.prank(address(0xBAD));
        token.permit(owner, spender, 1 ether, deadline, v, r, s);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 1 ether, deadline, v, r, s);
        assertEq(token.allowance(owner, spender), 1 ether);
    }

    function test_domainSeparatorManualRecompute() public view {
        bytes32 expected = keccak256(
            abi.encode(
                token.DOMAIN_TYPEHASH(),
                keccak256(bytes("Mock Permit Token")),
                keccak256(bytes("1")),
                block.chainid,
                address(token)
            )
        );
        assertEq(token.DOMAIN_SEPARATOR(), expected);
    }

    // ---------- V2 finding A: front-run residual ----------

    function testV2_frontRunResidualExactPastDeadlineSpendable() public {
        // Owner signs permit+action bundle intent; attacker lands permit
        // alone. Allowance residual is the FULL signed value, survives the
        // deadline, and the spender can consume it afterwards. Only the
        // owner overwriting (approve) or the spender spending clears it.
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 42 ether, 0, deadline);
        vm.prank(address(0xBAD));
        token.permit(owner, spender, 42 ether, deadline, v, r, s);
        assertEq(token.allowance(owner, spender), 42 ether); // exact residual
        // Owner's own bundled submission reverts (nonce consumed)...
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, 42 ether, deadline, v, r, s);
        // ...but the residual does not care: deadline expiry clears nothing.
        vm.warp(deadline + 365 days);
        assertEq(token.allowance(owner, spender), 42 ether);
        // Spender consumes the residual long after the deadline.
        vm.prank(spender);
        token.transferFrom(owner, spender, 42 ether);
        assertEq(token.allowance(owner, spender), 0);
        assertEq(token.balanceOf(spender), 42 ether);
    }

    function testV2_residualClearedOnlyByOwnerOverwrite() public {
        uint256 deadline = block.timestamp + 1 hours;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 9 ether, 0, deadline);
        vm.prank(address(0xBAD));
        token.permit(owner, spender, 9 ether, deadline, v, r, s);
        vm.warp(deadline + 30 days);
        assertEq(token.allowance(owner, spender), 9 ether);
        vm.prank(owner);
        token.approve(spender, 0);
        assertEq(token.allowance(owner, spender), 0);
    }

    // ---------- V2 finding B: cross-instance domain reuse ----------

    function _sharedPair(bool lowS) internal returns (MockPermitTokenV2 a, MockPermitTokenV2 b) {
        address sharedDomain = address(0xD04A1); // one verifyingContract identity
        a = new MockPermitTokenV2(lowS, false, sharedDomain);
        b = new MockPermitTokenV2(lowS, false, sharedDomain);
        a.mint(owner, 1_000_000 ether);
        b.mint(owner, 1_000_000 ether);
    }

    function testV2_crossInstanceSameDomainDoubleLandLowSOn() public {
        (MockPermitTokenV2 a, MockPermitTokenV2 b) = _sharedPair(true);
        assertEq(a.DOMAIN_SEPARATOR(), b.DOMAIN_SEPARATOR());
        assertTrue(address(a) != address(b));
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(a, PK, owner, spender, 5 ether, 0, deadline);
        // ONE signature, both instances: independent nonces both at 0.
        a.permit(owner, spender, 5 ether, deadline, v, r, s);
        b.permit(owner, spender, 5 ether, deadline, v, r, s);
        assertEq(a.allowance(owner, spender), 5 ether);
        assertEq(b.allowance(owner, spender), 5 ether);
        assertEq(a.nonces(owner), 1);
        assertEq(b.nonces(owner), 1);
        // Low-s enforcement is irrelevant here: the ORIGINAL landed twice.
        // The malleated twin is rejected on both, and changes nothing.
        uint8 vTwin = v == 27 ? 28 : 27;
        bytes32 sTwin = bytes32(SECP256K1_N_V2 - uint256(s));
        vm.expectRevert(MockPermitTokenV2.InvalidS.selector);
        a.permit(owner, spender, 5 ether, deadline, vTwin, r, sTwin);
        vm.expectRevert(MockPermitTokenV2.InvalidS.selector);
        b.permit(owner, spender, 5 ether, deadline, vTwin, r, sTwin);
    }

    function testV2_crossInstanceSameDomainLowSOffBothFormsLand() public {
        (MockPermitTokenV2 a, MockPermitTokenV2 b) = _sharedPair(false);
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(a, PK, owner, spender, 5 ether, 0, deadline);
        uint8 vTwin = v == 27 ? 28 : 27;
        bytes32 sTwin = bytes32(SECP256K1_N_V2 - uint256(s));
        // Original on A, twin on B: malleability only adds a second FORM;
        // domain reuse is what lets either form land twice.
        a.permit(owner, spender, 5 ether, deadline, v, r, s);
        b.permit(owner, spender, 5 ether, deadline, vTwin, r, sTwin);
        assertEq(a.allowance(owner, spender), 5 ether);
        assertEq(b.allowance(owner, spender), 5 ether);
    }

    function testV2_distinctDomainsNoDoubleLandControl() public {
        // Control: no override => verifyingContract differs => one landing.
        MockPermitTokenV2 other = new MockPermitTokenV2(true, false, address(0));
        other.mint(owner, 1_000_000 ether);
        assertTrue(token.DOMAIN_SEPARATOR() != other.DOMAIN_SEPARATOR());
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 5 ether, 0, deadline);
        token.permit(owner, spender, 5 ether, deadline, v, r, s);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        other.permit(owner, spender, 5 ether, deadline, v, r, s);
        assertEq(other.allowance(owner, spender), 0);
    }

    // ---------- V2 finding C: chainId round-trip revival ----------

    function testV2_chainIdRoundTripRevivesUnconsumedSig() public {
        vm.chainId(1);
        MockPermitTokenV2 t = new MockPermitTokenV2(true, false, address(0));
        t.mint(owner, 1_000_000 ether);
        bytes32 sepAt1 = t.DOMAIN_SEPARATOR();
        uint256 deadline = block.timestamp + 30 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(t, PK, owner, spender, 7 ether, 0, deadline);
        vm.chainId(2); // fork away: domain changes, sig dead here
        assertTrue(t.DOMAIN_SEPARATOR() != sepAt1);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        t.permit(owner, spender, 7 ether, deadline, v, r, s);
        assertEq(t.nonces(owner), 0); // failure burned nothing
        vm.chainId(1); // chainId restored: original separator returns EXACTLY
        assertEq(t.DOMAIN_SEPARATOR(), sepAt1);
        // Unconsumed pre-fork signature revives in full. Rebuild binds only
        // the current chainId, not fork history or deployment generation.
        t.permit(owner, spender, 7 ether, deadline, v, r, s);
        assertEq(t.allowance(owner, spender), 7 ether);
        assertEq(t.nonces(owner), 1);
    }

    function testV2_consumedBeforeForkDoesNotRevive() public {
        vm.chainId(1);
        MockPermitTokenV2 t = new MockPermitTokenV2(true, false, address(0));
        t.mint(owner, 1_000_000 ether);
        uint256 deadline = block.timestamp + 30 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(t, PK, owner, spender, 7 ether, 0, deadline);
        t.permit(owner, spender, 7 ether, deadline, v, r, s); // consumed at 1
        vm.chainId(2);
        vm.chainId(1); // domain restored, but nonce moved: no revival
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        t.permit(owner, spender, 7 ether, deadline, v, r, s);
        assertEq(t.nonces(owner), 1);
    }

    function testV2_expiredDuringExcursionStaysDeadOnReturn() public {
        vm.chainId(1);
        MockPermitTokenV2 t = new MockPermitTokenV2(true, false, address(0));
        t.mint(owner, 1_000_000 ether);
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(t, PK, owner, spender, 7 ether, 0, deadline);
        vm.chainId(2);
        vm.warp(deadline + 1); // expires while away
        vm.chainId(1);
        vm.expectRevert(abi.encodeWithSelector(MockPermitTokenV2.ExpiredDeadline.selector, deadline));
        t.permit(owner, spender, 7 ether, deadline, v, r, s);
        assertEq(t.allowance(owner, spender), 0);
    }

    // ---------- V2 finding D: boundary residual, retry != validity ----------

    function testV2_boundarySuccessResidualUnboundedByWindow() public {
        // Lands at block.timestamp == deadline (inclusive). Whatever the
        // inclusion-window width (slot length is not a manipulation
        // range), the allowance it leaves has NO expiry of its own.
        uint256 deadline = block.timestamp;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 11 ether, 0, deadline);
        token.permit(owner, spender, 11 ether, deadline, v, r, s);
        vm.warp(block.timestamp + 10 * 365 days);
        assertEq(token.allowance(owner, spender), 11 ether);
        vm.prank(spender);
        token.transferFrom(owner, spender, 11 ether);
        assertEq(token.balanceOf(spender), 11 ether);
    }

    function testV2_expiredRetriesBurnNoNonceExtendNothing() public {
        uint256 deadline = block.timestamp + 1 hours;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, 3 ether, 0, deadline);
        vm.warp(deadline + 12); // past any boundary window
        for (uint256 i = 0; i < 5; i++) {
            vm.expectRevert(abi.encodeWithSelector(MockPermitTokenV2.ExpiredDeadline.selector, deadline));
            token.permit(owner, spender, 3 ether, deadline, v, r, s);
            vm.warp(block.timestamp + 12);
        }
        assertEq(token.nonces(owner), 0); // retries burned nothing...
        assertEq(token.allowance(owner, spender), 0); // ...and granted nothing
        // Same nonce still usable by a FRESH signature: retry surface is
        // about the nonce slot, not about extending the old validity.
        uint256 later = block.timestamp + 1 days;
        (v, r, s) = _sign(token, PK, owner, spender, 3 ether, 0, later);
        token.permit(owner, spender, 3 ether, later, v, r, s);
        assertEq(token.allowance(owner, spender), 3 ether);
    }

    // ---------- fuzz ----------

    function testFuzz_permitExact(uint256 pkSeed, uint256 value, uint256 ttl) public {
        uint256 pk = bound(pkSeed, 1, SECP256K1_N_V2 - 1);
        address o = vm.addr(pk);
        value = bound(value, 0, type(uint128).max);
        uint256 deadline = block.timestamp + bound(ttl, 0, 365 days);
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, pk, o, spender, value, 0, deadline);
        token.permit(o, spender, value, deadline, v, r, s);
        assertEq(token.allowance(o, spender), value);
        assertEq(token.nonces(o), 1);
    }

    function testFuzz_tamperedValueReverts(uint256 value, uint256 delta) public {
        value = bound(value, 0, type(uint128).max);
        delta = bound(delta, 1, type(uint128).max);
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, value, 0, deadline);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        token.permit(owner, spender, value + delta, deadline, v, r, s);
    }

    function testFuzzV2_frontRunResidualExact(uint256 value, uint256 warpPast) public {
        value = bound(value, 0, 1_000_000 ether);
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(token, PK, owner, spender, value, 0, deadline);
        vm.prank(address(0xBAD));
        token.permit(owner, spender, value, deadline, v, r, s);
        vm.warp(deadline + bound(warpPast, 0, 10 * 365 days));
        assertEq(token.allowance(owner, spender), value);
    }

    function testFuzzV2_crossInstanceDoubleLand(uint256 value) public {
        value = bound(value, 0, 1_000_000 ether);
        (MockPermitTokenV2 a, MockPermitTokenV2 b) = _sharedPair(true);
        uint256 deadline = block.timestamp + 1 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(a, PK, owner, spender, value, 0, deadline);
        a.permit(owner, spender, value, deadline, v, r, s);
        b.permit(owner, spender, value, deadline, v, r, s);
        assertEq(a.allowance(owner, spender), value);
        assertEq(b.allowance(owner, spender), value);
    }

    function testFuzzV2_chainRoundTripRevival(uint256 value) public {
        value = bound(value, 0, 1_000_000 ether);
        vm.chainId(1);
        MockPermitTokenV2 t = new MockPermitTokenV2(true, false, address(0));
        t.mint(owner, 1_000_000 ether);
        uint256 deadline = block.timestamp + 30 days;
        (uint8 v, bytes32 r, bytes32 s) = _sign(t, PK, owner, spender, value, 0, deadline);
        vm.chainId(2);
        vm.expectRevert(MockPermitTokenV2.InvalidSignature.selector);
        t.permit(owner, spender, value, deadline, v, r, s);
        vm.chainId(1);
        t.permit(owner, spender, value, deadline, v, r, s);
        assertEq(t.allowance(owner, spender), value);
    }

    // ---------- invariant ----------

    function invariant_nonceEqualsSuccessfulPermits() public view {
        for (uint256 i = 0; i < 3; i++) {
            address o = handler.owners(i);
            assertEq(token.nonces(o), handler.ghostPermitSuccess(o));
        }
    }

    function invariant_allowanceMatchesGhost() public view {
        for (uint256 i = 0; i < 3; i++) {
            for (uint256 j = 0; j < 2; j++) {
                address o = handler.owners(i);
                address sp = handler.spenders(j);
                assertEq(token.allowance(o, sp), handler.ghostAllowance(o, sp));
            }
        }
    }

    function invariant_replayAndExpiredNeverSucceed() public view {
        assertEq(handler.ghostReplaySuccess(), 0);
        assertEq(handler.ghostExpiredSuccess(), 0);
    }

    function invariant_supplyConserved() public view {
        uint256 sum = token.balanceOf(owner);
        for (uint256 i = 0; i < 3; i++) {
            sum += token.balanceOf(handler.owners(i));
        }
        for (uint256 j = 0; j < 2; j++) {
            sum += token.balanceOf(handler.spenders(j));
        }
        assertEq(sum, token.totalSupply());
    }
}
