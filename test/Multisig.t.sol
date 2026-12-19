// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// Minimal Gnosis Safe-style threshold multisig, one file, mocks injected.
// Semantics mirrored from Safe (simplified SafeTx: no operation/gas fields):
//   - Owners are a sentinel-headed linked list (SENTINEL = address(0x1)).
//   - execTransaction verifies exactly `threshold` packed 65-byte
//     signatures; signer addresses must be STRICTLY ASCENDING. That
//     ordering rule, not a seen-set, is what makes one owner signing
//     twice (or a malleated twin signature) count only once: the second
//     copy recovers the same address and fails signer > lastSigner.
//   - No low-s check (like Safe): a malleated twin (r, n - s, v ^ 1) is a
//     valid signature for the same signer. Harmless here because ordering
//     + nonce, not signature uniqueness, carry the security.
//   - nonce is consumed BEFORE the inner call and stays consumed even if
//     the inner call fails (execTransaction returns false, does not
//     revert). Signature-check failure reverts and burns nothing.
//   - addOwner/removeOwner/changeThreshold are onlySelf: reachable only
//     as a threshold-signed transaction whose target is the Safe itself.
// @dev Quantifier notes, stated before the tests so nobody over-reads them:
//      - "threshold signatures" = threshold DISTINCT current owners, in
//        ascending address order, over THIS Safe on THIS chainId at the
//        CURRENT nonce. Extra signatures past threshold are ignored,
//        even garbage ones (pinned by test).
//      - "nonce prevents replay" includes the inner-failure case: a
//        signed tx that executed-and-failed can never be re-submitted.
//        The flip side is liveness: a failing tx burns its nonce, so
//        every other pre-signed tx for later nonces must be re-signed
//        only if it assumed this one succeeded in order... no: nonces
//        are sequential, so pre-signing nonce N+1 before N lands is a
//        bet on N landing at all, success or failure.
//      - Owner-set changes apply to the NEXT transaction. Signatures
//        collected from an owner who is then removed are worthless;
//        signatures from a newly added owner count immediately.

// V2 (post-review, 2026-12-17): four finding-driven additions.
//   A. Config-revival: signatures bind the transaction, NOT a config
//      snapshot. A single-owner pre-signature collected under 2-of-3
//      (insufficient then) EXECUTES after remove -> add-back ->
//      lower-threshold, by the re-added owner alone, below the original
//      threshold intent. An owner-set hash cannot stop this: the set is
//      restored identical. A monotonic configEpoch bound into the tx
//      hash kills the stale pre-signature (bindConfigEpoch variant);
//      fresh signatures at the current epoch still land.
//   B. Queue liveness: a failed head tx invalidates only its own nonce
//      slot, not the whole pre-signed queue -- an independent suffix
//      still lands. But if the head was a CONFIG dependency, the suffix
//      signed against the post-config world stalls until the config
//      actually lands and the suffix is re-signed. Correct quantifier:
//      each nonce consumed at most once; no business-success or
//      queue-liveness guarantee.
//   C. Nested exec: no signature-free nesting path, but a fully signed
//      inner execTransaction inside the outer call burns its OWN nonce
//      (two layers, two burns) and can even change the owner set
//      mid-outer-execution -- config is not frozen for the outer frame.
//      Inner signature failure burns nothing; inner business failure
//      burns the inner nonce only.
//   D. Extended signature types break ecrecover-only identity parsing:
//      v=0 EIP-1271 contract signer, v=1 approved-hash, v=27/28 ECDSA.
//      All three branches resolve to ONE identity space with the same
//      assertions: authenticated per branch, CURRENT owner, strictly
//      ascending across types (same identity via two branches is a
//      duplicate). 1271 STATICCALL is read-only, not deterministic:
//      a state-dependent wallet can flip between check and exec.

uint256 constant SECP256K1_N_MSIG_V2 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141;

contract MockSafeV2 {
    address public constant SENTINEL = address(0x1);

    mapping(address => address) public owners; // linked list next pointers
    uint256 public ownerCount;
    uint256 public threshold;
    uint256 public nonce;
    /// @dev Monotonic config version: +1 on every successful owner-set or
    ///      threshold change. Only bound into the tx hash when
    ///      bindConfigEpoch is set (the V2 fix variant); legacy mode
    ///      tracks it but does not bind it, which is exactly the hole.
    uint256 public configEpoch;
    bool public immutable bindConfigEpoch;
    /// @dev Safe approved-hash signatures (v=1): approver -> txHash -> 1.
    mapping(address => mapping(bytes32 => uint256)) public approvedHashes;

    bytes32 public constant DOMAIN_TYPEHASH = keccak256("EIP712Domain(uint256 chainId,address verifyingContract)");
    bytes32 public constant SAFE_TX_TYPEHASH = keccak256("SafeTx(address to,uint256 value,bytes data,uint256 nonce)");
    bytes32 public constant SAFE_TX_EPOCH_TYPEHASH =
        keccak256("SafeTx(address to,uint256 value,bytes data,uint256 nonce,uint256 configEpoch)");
    bytes4 public constant EIP1271_MAGIC = 0x1626ba7e;

    event ExecutionSuccess(bytes32 txHash);
    event ExecutionFailure(bytes32 txHash);
    event AddedOwner(address owner);
    event RemovedOwner(address owner);
    event ChangedThreshold(uint256 threshold);

    error InvalidThreshold();
    error InvalidOwner();
    error DuplicateOwner();
    error NotSelf();
    error SignaturesTooShort();
    error InvalidSigner();
    error SignerOrder();
    error InvalidSignatureType();
    error ContractSignatureInvalid();

    constructor(address[] memory owners_, uint256 threshold_, bool bindConfigEpoch_) {
        bindConfigEpoch = bindConfigEpoch_;
        if (threshold_ == 0 || threshold_ > owners_.length) revert InvalidThreshold();
        address prev = SENTINEL;
        for (uint256 i = 0; i < owners_.length; i++) {
            address owner = owners_[i];
            if (owner == address(0) || owner == SENTINEL) revert InvalidOwner();
            if (owners[owner] != address(0)) revert DuplicateOwner();
            owners[prev] = owner;
            // Placeholder BEFORE advancing prev: without it, an owner
            // repeated adjacently (owners[i] == owners[i-1]) passes the
            // duplicate check because owners[prev] is not set yet,
            // producing a self-loop list with ownerCount overstated and
            // a threshold no distinct-signer set can ever reach.
            owners[owner] = SENTINEL;
            prev = owner;
        }
        owners[prev] = SENTINEL;
        ownerCount = owners_.length;
        threshold = threshold_;
    }

    modifier onlySelf() {
        if (msg.sender != address(this)) revert NotSelf();
        _;
    }

    function isOwner(address owner) public view returns (bool) {
        return owner != SENTINEL && owners[owner] != address(0);
    }

    function getOwners() public view returns (address[] memory result) {
        result = new address[](ownerCount);
        address cur = owners[SENTINEL];
        for (uint256 i = 0; i < ownerCount; i++) {
            result[i] = cur;
            cur = owners[cur];
        }
    }

    function domainSeparator() public view returns (bytes32) {
        return keccak256(abi.encode(DOMAIN_TYPEHASH, block.chainid, address(this)));
    }

    function getTransactionHash(address to, uint256 value, bytes memory data, uint256 nonce_)
        public
        view
        returns (bytes32)
    {
        bytes32 structHash = bindConfigEpoch
            ? keccak256(abi.encode(SAFE_TX_EPOCH_TYPEHASH, to, value, keccak256(data), nonce_, configEpoch))
            : keccak256(abi.encode(SAFE_TX_TYPEHASH, to, value, keccak256(data), nonce_));
        return keccak256(abi.encodePacked("\x19\x01", domainSeparator(), structHash));
    }

    /// @dev Three signature branches, ONE identity space (Safe semantics):
    ///      v=27/28 ECDSA ecrecover; v=1 approved-hash (r = approver,
    ///      valid iff approvedHashes[approver][txHash] set or the caller
    ///      IS the approver); v=0 EIP-1271 contract signer (r = contract,
    ///      s = offset into `signatures` of length-prefixed signature
    ///      bytes, STATICCALL isValidSignature must return the magic).
    ///      Every branch then faces the same two assertions: signer is a
    ///      CURRENT owner, and identities strictly ascend across types.
    function checkSignatures(bytes32 txHash, bytes memory signatures) public view {
        uint256 required = threshold;
        if (signatures.length < required * 65) revert SignaturesTooShort();
        address lastSigner = address(0);
        for (uint256 i = 0; i < required; i++) {
            bytes32 r;
            bytes32 s;
            uint8 v;
            assembly {
                let base := add(signatures, 0x20)
                r := mload(add(base, mul(i, 65)))
                s := mload(add(base, add(mul(i, 65), 32)))
                v := byte(0, mload(add(base, add(mul(i, 65), 64))))
            }
            address signer;
            if (v == 0) {
                signer = address(uint160(uint256(r)));
                uint256 offset = uint256(s);
                if (offset + 32 > signatures.length) revert ContractSignatureInvalid();
                uint256 sigLen;
                assembly {
                    sigLen := mload(add(add(signatures, 0x20), offset))
                }
                if (offset + 32 + sigLen > signatures.length) revert ContractSignatureInvalid();
                bytes memory contractSig = new bytes(sigLen);
                for (uint256 k = 0; k < sigLen; k++) {
                    contractSig[k] = signatures[offset + 32 + k];
                }
                (bool ok, bytes memory ret) =
                    signer.staticcall(abi.encodeWithSignature("isValidSignature(bytes32,bytes)", txHash, contractSig));
                if (!ok || ret.length < 32 || abi.decode(ret, (bytes4)) != EIP1271_MAGIC) {
                    revert ContractSignatureInvalid();
                }
            } else if (v == 1) {
                signer = address(uint160(uint256(r)));
                if (approvedHashes[signer][txHash] == 0 && msg.sender != signer) revert InvalidSigner();
            } else if (v == 27 || v == 28) {
                signer = ecrecover(txHash, v, r, s);
                if (signer == address(0)) revert InvalidSigner();
            } else {
                revert InvalidSignatureType();
            }
            if (!isOwner(signer)) revert InvalidSigner();
            if (signer <= lastSigner) revert SignerOrder();
            lastSigner = signer;
        }
    }

    /// @dev Approve a tx hash for approved-hash (v=1) signatures. Only the
    ///      caller can approve for itself; nobody can approve as another.
    function approveHash(bytes32 txHash) external {
        approvedHashes[msg.sender][txHash] = 1;
    }

    function execTransaction(address to, uint256 value, bytes memory data, bytes memory signatures)
        external
        payable
        returns (bool success)
    {
        bytes32 txHash = getTransactionHash(to, value, data, nonce);
        checkSignatures(txHash, signatures);
        nonce++;
        (success,) = to.call{value: value}(data);
        if (success) emit ExecutionSuccess(txHash);
        else emit ExecutionFailure(txHash);
    }

    function addOwnerWithThreshold(address owner, uint256 newThreshold) external onlySelf {
        if (owner == address(0) || owner == SENTINEL) revert InvalidOwner();
        if (owners[owner] != address(0)) revert DuplicateOwner();
        owners[owner] = owners[SENTINEL];
        owners[SENTINEL] = owner;
        ownerCount++;
        emit AddedOwner(owner);
        _changeThreshold(newThreshold);
    }

    function removeOwner(address prevOwner, address owner, uint256 newThreshold) external onlySelf {
        if (owner == address(0) || owner == SENTINEL) revert InvalidOwner();
        if (owners[prevOwner] != owner) revert InvalidOwner();
        owners[prevOwner] = owners[owner];
        owners[owner] = address(0);
        ownerCount--;
        emit RemovedOwner(owner);
        _changeThreshold(newThreshold);
    }

    function changeThreshold(uint256 newThreshold) external onlySelf {
        _changeThreshold(newThreshold);
    }

    function _changeThreshold(uint256 newThreshold) internal {
        if (newThreshold == 0 || newThreshold > ownerCount) revert InvalidThreshold();
        threshold = newThreshold;
        configEpoch++;
        emit ChangedThreshold(newThreshold);
    }

    receive() external payable {}
}

contract MockTargetV2 {
    uint256 public pings;
    uint256 public totalReceived;

    function ping() external payable {
        pings++;
        totalReceived += msg.value;
    }

    function boom() external payable {
        revert("boom");
    }
}

/// @dev During its callback it tries (a) direct addOwner (msg.sender is the
///      target, not the Safe) and (b) reentrant execTransaction with the
///      very signatures currently executing (nonce already consumed).
contract ReentrantTargetV2 {
    MockSafeV2 public safe;
    address public to;
    uint256 public value;
    bytes public data;
    bytes public signatures;
    bool public directAdminSucceeded;
    bool public reexecSucceeded;
    uint256 public pings;

    function arm(MockSafeV2 safe_, address to_, uint256 value_, bytes memory data_, bytes memory signatures_) external {
        safe = safe_;
        to = to_;
        value = value_;
        data = data_;
        signatures = signatures_;
    }

    function ping() external payable {
        pings++;
        try safe.addOwnerWithThreshold(address(0xBAD), 1) {
            directAdminSucceeded = true;
        } catch {}
        try safe.execTransaction(to, value, data, signatures) returns (bool ok) {
            reexecSucceeded = ok;
        } catch {}
    }
}

/// @dev EIP-1271 contract signer: validates an ECDSA signature by its
///      configured key over the raw hash. `accept` flag models a
///      state-dependent wallet: STATICCALL is read-only, but the answer
///      can still flip between check and exec when state changes.
contract Mock1271WalletV2 {
    address public signerKey;
    bool public accept = true;
    bool public revertMode;

    constructor(address signerKey_) {
        signerKey = signerKey_;
    }

    function setAccept(bool accept_) external {
        accept = accept_;
    }

    function setRevertMode(bool revertMode_) external {
        revertMode = revertMode_;
    }

    function isValidSignature(bytes32 hash, bytes memory signature) external view returns (bytes4) {
        if (revertMode) revert("wallet down");
        if (!accept || signature.length != 65) return 0xffffffff;
        bytes32 r;
        bytes32 s_;
        uint8 v;
        assembly {
            r := mload(add(signature, 0x20))
            s_ := mload(add(signature, 0x40))
            v := byte(0, mload(add(signature, 0x60)))
        }
        return ecrecover(hash, v, r, s_) == signerKey ? bytes4(0x1626ba7e) : bytes4(0xffffffff);
    }
}

/// @dev Outer-call target that submits a fully signed INNER
///      execTransaction mid-execution (nested layer), recording whether
///      the inner layer succeeded, returned false, or reverted.
contract NestingTargetV2 {
    MockSafeV2 public safe;
    address public innerTo;
    uint256 public innerValue;
    bytes public innerData;
    bytes public innerSigs;
    bool public innerReturned;
    bool public innerSuccess;
    bool public innerReverted;
    uint256 public pings;

    function arm(MockSafeV2 safe_, address to_, uint256 value_, bytes memory data_, bytes memory sigs_) external {
        safe = safe_;
        innerTo = to_;
        innerValue = value_;
        innerData = data_;
        innerSigs = sigs_;
    }

    function ping() external payable {
        pings++;
        try safe.execTransaction(innerTo, innerValue, innerData, innerSigs) returns (bool ok) {
            innerReturned = true;
            innerSuccess = ok;
        } catch {
            innerReverted = true;
        }
    }
}

contract MultisigHandlerV2 is Test {
    MockSafeV2 public safe;
    MockTargetV2 public target;

    uint256[5] public sortedPks;
    address[5] public sortedAddrs;
    bool[5] public ghostIsOwner;
    uint256 public ghostNonce;
    uint256 public ghostPings;
    uint256 public ghostValue;
    uint256 public ghostBadSuccess;
    uint256 public ghostDirectSuccess;
    uint256 public ghostInnerFailures;
    uint256 public ghostEpoch;

    // Last landed tx, for replay attempts.
    address public lastTo;
    uint256 public lastValue;
    bytes public lastData;
    bytes public lastSigs;
    bool public lastSet;

    constructor() {
        uint256[5] memory pks = [uint256(0xA11CE), uint256(0xB0B), uint256(0xCAFE), uint256(0xD00D), uint256(0xE5E)];
        // Bubble-sort keys by derived address ascending (signature order).
        for (uint256 i = 0; i < 5; i++) {
            for (uint256 j = i + 1; j < 5; j++) {
                if (vm.addr(pks[j]) < vm.addr(pks[i])) (pks[i], pks[j]) = (pks[j], pks[i]);
            }
        }
        for (uint256 i = 0; i < 5; i++) {
            sortedPks[i] = pks[i];
            sortedAddrs[i] = vm.addr(pks[i]);
        }
        address[] memory initial = new address[](3);
        for (uint256 i = 0; i < 3; i++) {
            initial[i] = sortedAddrs[i];
            ghostIsOwner[i] = true;
        }
        safe = new MockSafeV2(initial, 2, false);
        target = new MockTargetV2();
        vm.deal(address(safe), 100 ether);
    }

    function _currentOwnerIdxs() internal view returns (uint256[] memory idxs) {
        uint256 count;
        for (uint256 i = 0; i < 5; i++) {
            if (ghostIsOwner[i]) count++;
        }
        idxs = new uint256[](count);
        uint256 k;
        for (uint256 i = 0; i < 5; i++) {
            if (ghostIsOwner[i]) idxs[k++] = i;
        }
    }

    /// @dev Pack signatures for the signer set `mask` (bit i = sortedPks[i])
    ///      in ascending address order, as the Safe demands.
    function _pack(address to, uint256 value, bytes memory data, uint256 mask)
        internal
        view
        returns (bytes memory sigs)
    {
        bytes32 txHash = safe.getTransactionHash(to, value, data, safe.nonce());
        for (uint256 i = 0; i < 5; i++) {
            if (mask & (1 << i) != 0) {
                (uint8 v, bytes32 r, bytes32 s) = vm.sign(sortedPks[i], txHash);
                sigs = abi.encodePacked(sigs, r, s, v);
            }
        }
    }

    /// @dev Mask of `count` current owners starting at rotation offset.
    function _ownerMask(uint256 count, uint256 offset) internal view returns (uint256 mask) {
        uint256[] memory idxs = _currentOwnerIdxs();
        for (uint256 k = 0; k < count; k++) {
            mask |= 1 << idxs[(offset + k) % idxs.length];
        }
    }

    function _execSigned(address to, uint256 value, bytes memory data, uint256 offset) internal returns (bool success) {
        bytes memory sigs = _pack(to, value, data, _ownerMask(safe.threshold(), offset));
        success = safe.execTransaction(to, value, data, sigs);
        ghostNonce++;
        lastTo = to;
        lastValue = value;
        lastData = data;
        lastSigs = sigs;
        lastSet = true;
        if (!success) ghostInnerFailures++;
    }

    function execValid(uint256 offset, uint256 value) external {
        value = bound(value, 0, 0.01 ether);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bool ok = _execSigned(address(target), value, data, offset);
        if (ok) {
            ghostPings++;
            ghostValue += value;
        }
    }

    function execInnerFail(uint256 offset) external {
        bytes memory data = abi.encodeCall(MockTargetV2.boom, ());
        _execSigned(address(target), 0, data, offset);
    }

    /// @dev mode: 0 insufficient, 1 duplicate signer, 2 unsorted,
    ///      3 non-owner in set, 4 replay of last landed tx.
    function execBad(uint256 modeSeed, uint256 offset) external {
        uint256 mode = modeSeed % 5;
        uint256 thr = safe.threshold();
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        if (mode == 4) {
            if (!lastSet) return;
            try safe.execTransaction(lastTo, lastValue, lastData, lastSigs) returns (bool ok) {
                if (ok) ghostBadSuccess++;
            } catch {}
            return;
        }
        bytes memory sigs;
        if (mode == 0) {
            sigs = _pack(address(target), 0, data, _ownerMask(thr - 1, offset));
        } else if (mode == 1) {
            if (thr < 2) return; // one copy is legitimately enough at thr=1
            uint256[] memory idxs = _currentOwnerIdxs();
            uint256 one = idxs[offset % idxs.length];
            bytes memory single = _pack(address(target), 0, data, 1 << one);
            for (uint256 k = 0; k < thr; k++) {
                sigs = abi.encodePacked(sigs, single);
            }
        } else if (mode == 2) {
            if (thr < 2) return; // single signature has no order to break
            bytes memory sorted = _pack(address(target), 0, data, _ownerMask(thr, offset));
            // Reverse the 65-byte chunks.
            for (uint256 k = 0; k < thr; k++) {
                bytes memory chunk = new bytes(65);
                for (uint256 b = 0; b < 65; b++) {
                    chunk[b] = sorted[(thr - 1 - k) * 65 + b];
                }
                sigs = abi.encodePacked(sigs, chunk);
            }
        } else {
            // Replace the set with threshold signers including a non-owner:
            // take thr-1 owners plus one non-owner key.
            uint256 nonOwner = 5;
            for (uint256 i = 0; i < 5; i++) {
                if (!ghostIsOwner[i]) nonOwner = i;
            }
            if (nonOwner == 5) {
                // All five are owners; use an outsider key directly.
                bytes32 txHash = safe.getTransactionHash(address(target), 0, data, safe.nonce());
                bytes memory ownerPart = _pack(address(target), 0, data, _ownerMask(thr - 1, offset));
                (uint8 v, bytes32 r, bytes32 s) = vm.sign(0xBAD5EED, txHash);
                sigs = abi.encodePacked(ownerPart, r, s, v);
            } else {
                uint256 mask = _ownerMask(thr - 1, offset) | (1 << nonOwner);
                sigs = _pack(address(target), 0, data, mask);
            }
        }
        try safe.execTransaction(address(target), 0, data, sigs) returns (bool ok) {
            if (ok) ghostBadSuccess++;
        } catch {}
    }

    /// @dev Direct (non-self) admin attempts must always revert.
    function directAdmin(uint256 modeSeed) external {
        uint256 mode = modeSeed % 3;
        if (mode == 0) {
            try safe.addOwnerWithThreshold(address(0xBAD), 1) {
                ghostDirectSuccess++;
            } catch {}
        } else if (mode == 1) {
            address[] memory owners = safe.getOwners();
            try safe.removeOwner(safe.SENTINEL(), owners[0], 1) {
                ghostDirectSuccess++;
            } catch {}
        } else {
            try safe.changeThreshold(1) {
                ghostDirectSuccess++;
            } catch {}
        }
    }

    /// @dev Owner-set changes via threshold-signed self-call.
    ///      mode: 0 add candidate, 1 remove an owner, 2 change threshold.
    function execAdmin(uint256 modeSeed, uint256 offset) external {
        uint256 mode = modeSeed % 3;
        uint256 count = safe.ownerCount();
        uint256 thr = safe.threshold();
        if (mode == 0) {
            uint256 cand = 5;
            for (uint256 i = 0; i < 5; i++) {
                if (!ghostIsOwner[i]) cand = i;
            }
            if (cand == 5) return;
            bytes memory data = abi.encodeCall(MockSafeV2.addOwnerWithThreshold, (sortedAddrs[cand], thr));
            if (_execSigned(address(safe), 0, data, offset)) {
                ghostIsOwner[cand] = true;
                ghostEpoch++;
            }
        } else if (mode == 1) {
            if (count < 2) return;
            uint256[] memory idxs = _currentOwnerIdxs();
            uint256 victim = idxs[offset % idxs.length];
            uint256 newThr = thr > count - 1 ? count - 1 : thr;
            address[] memory owners = safe.getOwners();
            address prev = safe.SENTINEL();
            for (uint256 i = 0; i < owners.length; i++) {
                if (owners[i] == sortedAddrs[victim]) break;
                prev = owners[i];
            }
            bytes memory data = abi.encodeCall(MockSafeV2.removeOwner, (prev, sortedAddrs[victim], newThr));
            if (_execSigned(address(safe), 0, data, offset)) {
                ghostIsOwner[victim] = false;
                ghostEpoch++;
            }
        } else {
            uint256 newThr = 1 + (offset % count);
            bytes memory data = abi.encodeCall(MockSafeV2.changeThreshold, (newThr));
            if (_execSigned(address(safe), 0, data, offset)) ghostEpoch++;
        }
    }
}

contract MultisigInvariantV2Test is StdInvariant, Test {
    MultisigHandlerV2 handler;
    MockSafeV2 safe;
    MockTargetV2 target;

    uint256[5] pks;
    address[5] addrs;

    function setUp() public {
        handler = new MultisigHandlerV2();
        safe = handler.safe();
        target = handler.target();
        for (uint256 i = 0; i < 5; i++) {
            pks[i] = handler.sortedPks(i);
            addrs[i] = handler.sortedAddrs(i);
        }
        targetContract(address(handler));
    }

    // ---------- invariants ----------

    function invariant_thresholdBounds() public view {
        assertGe(safe.threshold(), 1);
        assertLe(safe.threshold(), safe.ownerCount());
        assertGe(safe.ownerCount(), 1);
    }

    function invariant_nonceGhost() public view {
        assertEq(safe.nonce(), handler.ghostNonce());
    }

    function invariant_configEpochGhost() public view {
        assertEq(safe.configEpoch(), handler.ghostEpoch());
    }

    function invariant_executionGhost() public view {
        assertEq(target.pings(), handler.ghostPings());
        assertEq(target.totalReceived(), handler.ghostValue());
        assertEq(address(safe).balance, 100 ether - handler.ghostValue());
    }

    function invariant_noBadOrDirectSuccess() public view {
        assertEq(handler.ghostBadSuccess(), 0);
        assertEq(handler.ghostDirectSuccess(), 0);
    }

    function invariant_ownerSetGhost() public view {
        address[] memory owners = safe.getOwners();
        assertEq(owners.length, safe.ownerCount());
        uint256 ghostCount;
        for (uint256 i = 0; i < 5; i++) {
            if (handler.ghostIsOwner(i)) ghostCount++;
        }
        assertEq(owners.length, ghostCount);
        for (uint256 i = 0; i < owners.length; i++) {
            assertTrue(owners[i] != address(0) && owners[i] != safe.SENTINEL());
            assertTrue(safe.isOwner(owners[i]));
            bool inGhost;
            for (uint256 j = 0; j < 5; j++) {
                if (handler.ghostIsOwner(j) && addrs[j] == owners[i]) inGhost = true;
            }
            assertTrue(inGhost);
            for (uint256 j = i + 1; j < owners.length; j++) {
                assertTrue(owners[i] != owners[j]);
            }
        }
    }

    // ---------- helpers for unit tests ----------

    function _freshSafe(uint256 ownerTotal, uint256 thr) internal returns (MockSafeV2 s, MockTargetV2 t) {
        address[] memory owners = new address[](ownerTotal);
        for (uint256 i = 0; i < ownerTotal; i++) {
            owners[i] = addrs[i];
        }
        s = new MockSafeV2(owners, thr, false);
        t = new MockTargetV2();
        vm.deal(address(s), 10 ether);
    }

    function _packFor(MockSafeV2 s, address to, uint256 value, bytes memory data, uint256 mask)
        internal
        view
        returns (bytes memory sigs)
    {
        bytes32 txHash = s.getTransactionHash(to, value, data, s.nonce());
        for (uint256 i = 0; i < 5; i++) {
            if (mask & (1 << i) != 0) {
                (uint8 v, bytes32 r, bytes32 s_) = vm.sign(pks[i], txHash);
                sigs = abi.encodePacked(sigs, r, s_, v);
            }
        }
    }

    // ---------- unit tests ----------

    function test_exactThresholdSucceedsBelowReverts() public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(3, 2);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory one = _packFor(s, address(t), 1 ether, data, 1);
        vm.expectRevert(MockSafeV2.SignaturesTooShort.selector);
        s.execTransaction(address(t), 1 ether, data, one);
        assertEq(s.nonce(), 0); // signature failure burns nothing
        bytes memory two = _packFor(s, address(t), 1 ether, data, 3);
        assertTrue(s.execTransaction(address(t), 1 ether, data, two));
        assertEq(t.pings(), 1);
        assertEq(t.totalReceived(), 1 ether);
        assertEq(s.nonce(), 1);
    }

    function test_duplicateSignerDoesNotCountTwice() public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(3, 2);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory single = _packFor(s, address(t), 0, data, 1);
        bytes memory dup = abi.encodePacked(single, single);
        vm.expectRevert(MockSafeV2.SignerOrder.selector);
        s.execTransaction(address(t), 0, data, dup);
        assertEq(t.pings(), 0);
    }

    function test_unsortedSignaturesRevert() public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(3, 2);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory sorted = _packFor(s, address(t), 0, data, 3);
        bytes memory reversed = new bytes(130);
        for (uint256 b = 0; b < 65; b++) {
            reversed[b] = sorted[65 + b];
            reversed[65 + b] = sorted[b];
        }
        vm.expectRevert(MockSafeV2.SignerOrder.selector);
        s.execTransaction(address(t), 0, data, reversed);
        // Same signatures, correct order: lands.
        assertTrue(s.execTransaction(address(t), 0, data, sorted));
    }

    function test_malleatedTwinSameSignerBlockedDistinctSignerOk() public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(3, 2);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes32 txHash = s.getTransactionHash(address(t), 0, data, s.nonce());
        (uint8 v0, bytes32 r0, bytes32 s0) = vm.sign(pks[0], txHash);
        // Twin of signer 0: same recovered address, different bytes.
        bytes32 sTwin = bytes32(SECP256K1_N_MSIG_V2 - uint256(s0));
        uint8 vTwin = v0 == 27 ? 28 : 27;
        assertEq(ecrecover(txHash, vTwin, r0, sTwin), addrs[0]);
        {
            bytes memory twinPair = abi.encodePacked(r0, s0, v0, r0, sTwin, vTwin);
            vm.expectRevert(MockSafeV2.SignerOrder.selector);
            s.execTransaction(address(t), 0, data, twinPair);
        }
        // But the twin as signer 0's ONE signature (no low-s rule) is fine.
        (uint8 v1, bytes32 r1, bytes32 s1) = vm.sign(pks[1], txHash);
        bytes memory twinPlusOther = abi.encodePacked(r0, sTwin, vTwin, r1, s1, v1);
        assertTrue(s.execTransaction(address(t), 0, data, twinPlusOther));
    }

    function test_replayAfterSuccessAndAfterInnerFailure() public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(3, 2);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory sigs = _packFor(s, address(t), 0, data, 3);
        assertTrue(s.execTransaction(address(t), 0, data, sigs));
        vm.expectRevert(); // nonce moved: hash differs, signers recover wrong
        s.execTransaction(address(t), 0, data, sigs);
        // Inner failure: returns false, nonce STILL consumed, replay dead.
        bytes memory boomData = abi.encodeCall(MockTargetV2.boom, ());
        bytes memory boomSigs = _packFor(s, address(t), 0, boomData, 3);
        assertFalse(s.execTransaction(address(t), 0, boomData, boomSigs));
        assertEq(s.nonce(), 2);
        vm.expectRevert();
        s.execTransaction(address(t), 0, boomData, boomSigs);
    }

    function test_removeOwnerThresholdGuard() public {
        (MockSafeV2 s,) = _freshSafe(3, 3);
        // Remove one owner keeping threshold 3 > 2 owners: inner call
        // fails, exec returns false, nonce burned, state untouched.
        address[] memory owners = s.getOwners();
        bytes memory bad = abi.encodeCall(MockSafeV2.removeOwner, (s.SENTINEL(), owners[0], 3));
        bytes memory badSigs = _packFor(s, address(s), 0, bad, 7);
        assertFalse(s.execTransaction(address(s), 0, bad, badSigs));
        assertEq(s.ownerCount(), 3);
        assertEq(s.threshold(), 3);
        assertEq(s.nonce(), 1);
        // Same removal with threshold lowered to 2: lands.
        bytes memory good = abi.encodeCall(MockSafeV2.removeOwner, (s.SENTINEL(), owners[0], 2));
        bytes memory goodSigs = _packFor(s, address(s), 0, good, 7);
        assertTrue(s.execTransaction(address(s), 0, good, goodSigs));
        assertEq(s.ownerCount(), 2);
        assertEq(s.threshold(), 2);
        assertFalse(s.isOwner(owners[0]));
    }

    function test_adminOnlySelf() public {
        (MockSafeV2 s,) = _freshSafe(3, 2);
        vm.expectRevert(MockSafeV2.NotSelf.selector);
        s.addOwnerWithThreshold(addrs[3], 2);
        vm.expectRevert(MockSafeV2.NotSelf.selector);
        s.changeThreshold(1);
        address[] memory owners = s.getOwners();
        address sentinel = s.SENTINEL();
        vm.expectRevert(MockSafeV2.NotSelf.selector);
        s.removeOwner(sentinel, owners[0], 1);
        // Via signed self-call all three work; new owner counts at once.
        bytes memory add = abi.encodeCall(MockSafeV2.addOwnerWithThreshold, (addrs[3], 2));
        assertTrue(s.execTransaction(address(s), 0, add, _packFor(s, address(s), 0, add, 3)));
        assertTrue(s.isOwner(addrs[3]));
        bytes memory chg = abi.encodeCall(MockSafeV2.changeThreshold, (3));
        // Signers 0 and 3 (mask 1001) prove the new owner already counts.
        assertTrue(s.execTransaction(address(s), 0, chg, _packFor(s, address(s), 0, chg, 9)));
        assertEq(s.threshold(), 3);
        // changeThreshold to 0 or above ownerCount: inner failure.
        bytes memory zero = abi.encodeCall(MockSafeV2.changeThreshold, (0));
        assertFalse(s.execTransaction(address(s), 0, zero, _packFor(s, address(s), 0, zero, 11)));
        bytes memory over = abi.encodeCall(MockSafeV2.changeThreshold, (5));
        assertFalse(s.execTransaction(address(s), 0, over, _packFor(s, address(s), 0, over, 11)));
        assertEq(s.threshold(), 3);
    }

    function test_reentrantTargetCannotAdminOrReplay() public {
        (MockSafeV2 s,) = _freshSafe(3, 2);
        ReentrantTargetV2 rt = new ReentrantTargetV2();
        bytes memory data = abi.encodeCall(ReentrantTargetV2.ping, ());
        bytes memory sigs = _packFor(s, address(rt), 0, data, 3);
        rt.arm(s, address(rt), 0, data, sigs);
        assertTrue(s.execTransaction(address(rt), 0, data, sigs));
        assertEq(rt.pings(), 1); // outer execution completed exactly once
        assertFalse(rt.directAdminSucceeded());
        assertFalse(rt.reexecSucceeded());
        assertEq(s.nonce(), 1);
        assertFalse(s.isOwner(address(0xBAD)));
    }

    function test_extraSignaturesIgnored() public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(3, 2);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory two = _packFor(s, address(t), 0, data, 3);
        bytes memory withGarbage = abi.encodePacked(two, bytes32(uint256(1)), bytes32(uint256(2)), uint8(27));
        assertTrue(s.execTransaction(address(t), 0, data, withGarbage));
        assertEq(t.pings(), 1);
    }

    function test_domainBindingOtherSafeAndChain() public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(3, 2);
        (MockSafeV2 s2,) = _freshSafe(3, 2);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory sigs = _packFor(s, address(t), 0, data, 3);
        vm.expectRevert(); // verifyingContract differs
        s2.execTransaction(address(t), 0, data, sigs);
        uint256 chainId = block.chainid;
        vm.chainId(chainId + 1);
        vm.expectRevert(); // fork: domain separator rebuilds, old sigs die
        s.execTransaction(address(t), 0, data, sigs);
        vm.chainId(chainId);
        assertTrue(s.execTransaction(address(t), 0, data, sigs));
    }

    function test_constructorValidation() public {
        address[] memory owners = new address[](2);
        owners[0] = addrs[0];
        owners[1] = addrs[1];
        vm.expectRevert(MockSafeV2.InvalidThreshold.selector);
        new MockSafeV2(owners, 0, false);
        vm.expectRevert(MockSafeV2.InvalidThreshold.selector);
        new MockSafeV2(owners, 3, false);
        owners[1] = addrs[0];
        vm.expectRevert(MockSafeV2.DuplicateOwner.selector);
        new MockSafeV2(owners, 1, false);
        owners[1] = address(0);
        vm.expectRevert(MockSafeV2.InvalidOwner.selector);
        new MockSafeV2(owners, 1, false);
        // Non-adjacent duplicate also rejected.
        address[] memory owners3 = new address[](3);
        owners3[0] = addrs[0];
        owners3[1] = addrs[1];
        owners3[2] = addrs[0];
        vm.expectRevert(MockSafeV2.DuplicateOwner.selector);
        new MockSafeV2(owners3, 2, false);
    }

    function test_insufficientBalanceInnerFailureBurnsNonce() public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(3, 2);
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory sigs = _packFor(s, address(t), 11 ether, data, 3);
        assertFalse(s.execTransaction(address(t), 11 ether, data, sigs));
        assertEq(s.nonce(), 1);
        assertEq(t.pings(), 0);
        assertEq(address(s).balance, 10 ether);
    }

    // ---------- fuzz ----------

    /// @dev Any subset of the 5 owners signing (ascending order) executes
    ///      iff its size reaches threshold. One Safe, nonce moves on
    ///      success, signatures rebuilt per run against current nonce.
    function testFuzz_subsetExecutesIffReachesThreshold(uint256 maskSeed) public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(5, 3);
        uint256 mask = maskSeed & 31;
        uint256 count;
        for (uint256 i = 0; i < 5; i++) {
            if (mask & (1 << i) != 0) count++;
        }
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory sigs = _packFor(s, address(t), 0, data, mask);
        if (count >= 3) {
            assertTrue(s.execTransaction(address(t), 0, data, sigs));
            assertEq(t.pings(), 1);
        } else {
            vm.expectRevert();
            s.execTransaction(address(t), 0, data, sigs);
            assertEq(t.pings(), 0);
            assertEq(s.nonce(), 0);
        }
    }

    /// @dev Duplicating any single owner's signature `threshold` times
    ///      never executes a threshold-2 Safe, for any owner choice.
    function testFuzz_duplicateNeverCounts(uint256 ownerSeed) public {
        (MockSafeV2 s, MockTargetV2 t) = _freshSafe(5, 2);
        uint256 one = ownerSeed % 5;
        bytes memory data = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory single = _packFor(s, address(t), 0, data, 1 << one);
        bytes memory dup = abi.encodePacked(single, single);
        vm.expectRevert(MockSafeV2.SignerOrder.selector);
        s.execTransaction(address(t), 0, data, dup);
        assertEq(t.pings(), 0);
    }

    // ---------- V2 helpers ----------

    function _packAtNonce(MockSafeV2 s, address to, uint256 value, bytes memory data, uint256 mask, uint256 nonce_)
        internal
        view
        returns (bytes memory sigs)
    {
        bytes32 txHash = s.getTransactionHash(to, value, data, nonce_);
        for (uint256 i = 0; i < 5; i++) {
            if (mask & (1 << i) != 0) {
                (uint8 v, bytes32 r, bytes32 s_) = vm.sign(pks[i], txHash);
                sigs = abi.encodePacked(sigs, r, s_, v);
            }
        }
    }

    function _ecEntry(uint256 pk, bytes32 txHash) internal pure returns (bytes memory) {
        (uint8 v, bytes32 r, bytes32 s_) = vm.sign(pk, txHash);
        return abi.encodePacked(r, s_, v);
    }

    function _approvedEntry(address approver) internal pure returns (bytes memory) {
        return abi.encodePacked(bytes32(uint256(uint160(approver))), bytes32(0), uint8(1));
    }

    function _contractEntry(address wallet, uint256 offset) internal pure returns (bytes memory) {
        return abi.encodePacked(bytes32(uint256(uint160(wallet))), bytes32(offset), uint8(0));
    }

    function _dyn(bytes memory sig65) internal pure returns (bytes memory) {
        return abi.encodePacked(uint256(sig65.length), sig65);
    }

    function _sorted2(address idA, bytes memory entryA, address idB, bytes memory entryB)
        internal
        pure
        returns (bytes memory)
    {
        return idA < idB ? abi.encodePacked(entryA, entryB) : abi.encodePacked(entryB, entryA);
    }

    function _safeWith(address[] memory owners, uint256 thr, bool bind)
        internal
        returns (MockSafeV2 s, MockTargetV2 t)
    {
        s = new MockSafeV2(owners, thr, bind);
        t = new MockTargetV2();
        vm.deal(address(s), 10 ether);
    }

    function _owners3() internal view returns (address[] memory owners) {
        owners = new address[](3);
        owners[0] = addrs[0];
        owners[1] = addrs[1];
        owners[2] = addrs[2];
    }

    // ---------- V2 A: config revival vs configEpoch ----------

    /// @dev Pre-sign (victim alone, nonce 3) under 2-of-3, then
    ///      remove victim -> add victim back -> lower threshold to 1.
    ///      Returns whether the stale pre-signature executed.
    function _execAdminMask(MockSafeV2 s, bytes memory data, uint256 mask) internal {
        assertTrue(s.execTransaction(address(s), 0, data, _packFor(s, address(s), 0, data, mask)));
    }

    function _runRevival(bool bind, uint256 victim) internal returns (bool executed, MockSafeV2 s, MockTargetV2 t) {
        (s, t) = _safeWith(_owners3(), 2, bind);
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        // Collected under 2-of-3: ONE signature, insufficient intent.
        bytes memory presig = _packAtNonce(s, address(t), 1 ether, ping, 1 << victim, 3);
        uint256 others = 7 ^ (1 << victim);
        address prev = victim == 0 ? s.SENTINEL() : addrs[victim - 1];
        _execAdminMask(s, abi.encodeCall(MockSafeV2.removeOwner, (prev, addrs[victim], 2)), others);
        assertFalse(s.isOwner(addrs[victim]));
        _execAdminMask(s, abi.encodeCall(MockSafeV2.addOwnerWithThreshold, (addrs[victim], 2)), others);
        _execAdminMask(s, abi.encodeCall(MockSafeV2.changeThreshold, (1)), others);
        // Owner set restored identical (set-hash cannot tell), epoch moved.
        assertEq(s.ownerCount(), 3);
        for (uint256 i = 0; i < 3; i++) {
            assertTrue(s.isOwner(addrs[i]));
        }
        assertEq(s.configEpoch(), 3);
        assertEq(s.threshold(), 1);
        assertEq(s.nonce(), 3);
        try s.execTransaction(address(t), 1 ether, ping, presig) returns (bool ok) {
            executed = ok;
        } catch {
            executed = false;
        }
    }

    function test_v2_legacyPresignRevivesBelowOriginalThreshold() public {
        (bool executed,, MockTargetV2 t) = _runRevival(false, 2);
        // Signed alone under 2-of-3, executed alone under restored set:
        // signature bound the tx, not the config snapshot.
        assertTrue(executed);
        assertEq(t.pings(), 1);
        assertEq(t.totalReceived(), 1 ether);
    }

    function test_v2_epochBoundPresignDeadFreshSigLands() public {
        (bool executed, MockSafeV2 s, MockTargetV2 t) = _runRevival(true, 2);
        assertFalse(executed);
        assertEq(t.pings(), 0);
        assertEq(s.nonce(), 3); // signature failure burned nothing
        // Epoch binding does not brick: fresh sig at current epoch lands.
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory fresh = _packFor(s, address(t), 1 ether, ping, 4);
        assertTrue(s.execTransaction(address(t), 1 ether, ping, fresh));
        assertEq(t.pings(), 1);
    }

    function testFuzz_v2_revivalLegacyVsEpochBound(uint256 victimSeed) public {
        uint256 victim = victimSeed % 3;
        (bool legacy,,) = _runRevival(false, victim);
        assertTrue(legacy);
        (bool bound,,) = _runRevival(true, victim);
        assertFalse(bound);
    }

    // ---------- V2 B: queue-head dependency stall ----------

    function test_v2_failedHeadIndependentSuffixLands() public {
        (MockSafeV2 s, MockTargetV2 t) = _safeWith(_owners3(), 2, false);
        bytes memory boom = abi.encodeCall(MockTargetV2.boom, ());
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory suffix = _packAtNonce(s, address(t), 0, ping, 3, 1);
        // Head executes-and-fails: only its own slot is invalidated.
        assertFalse(s.execTransaction(address(t), 0, boom, _packFor(s, address(t), 0, boom, 3)));
        assertEq(s.nonce(), 1);
        assertTrue(s.execTransaction(address(t), 0, ping, suffix));
        assertEq(t.pings(), 1);
    }

    function test_v2_configDependencyHeadFailureStallsSuffix() public {
        (MockSafeV2 s, MockTargetV2 t) = _safeWith(_owners3(), 2, false);
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        // Suffix pre-signed against the POST-config world: owner 3 member.
        bytes memory suffix = _packAtNonce(s, address(t), 0, ping, 1 | 8, 1);
        // Head config tx fails inside (duplicate owner): nonce burned,
        // config unchanged, suffix now stalls on membership.
        bytes memory badAdd = abi.encodeCall(MockSafeV2.addOwnerWithThreshold, (addrs[0], 2));
        assertFalse(s.execTransaction(address(s), 0, badAdd, _packFor(s, address(s), 0, badAdd, 3)));
        assertEq(s.nonce(), 1);
        assertFalse(s.isOwner(addrs[3]));
        vm.expectRevert(MockSafeV2.InvalidSigner.selector);
        s.execTransaction(address(t), 0, ping, suffix);
        // Config actually lands (consuming nonce 1): old suffix hash is
        // dead on nonce, recovery requires re-signing at the new nonce.
        bytes memory add = abi.encodeCall(MockSafeV2.addOwnerWithThreshold, (addrs[3], 2));
        assertTrue(s.execTransaction(address(s), 0, add, _packFor(s, address(s), 0, add, 3)));
        vm.expectRevert();
        s.execTransaction(address(t), 0, ping, suffix);
        bytes memory resigned = _packFor(s, address(t), 0, ping, 1 | 8);
        assertTrue(s.execTransaction(address(t), 0, ping, resigned));
        assertEq(t.pings(), 1);
    }

    // ---------- V2 C: nested exec, two layers two burns ----------

    function test_v2_nestedExecBurnsBothNonces() public {
        (MockSafeV2 s0, MockTargetV2 t0) = _safeWith(_owners3(), 2, false);
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory innerSigs = _packAtNonce(s0, address(t0), 0, ping, 3, 1);
        // Rebuild on the same safe via nesting target.
        NestingTargetV2 nt = new NestingTargetV2();
        nt.arm(s0, address(t0), 0, ping, innerSigs);
        bytes memory outer = abi.encodeCall(NestingTargetV2.ping, ());
        assertTrue(s0.execTransaction(address(nt), 0, outer, _packFor(s0, address(nt), 0, outer, 3)));
        assertTrue(nt.innerReturned());
        assertTrue(nt.innerSuccess());
        assertEq(t0.pings(), 1);
        assertEq(s0.nonce(), 2); // outer burn + inner burn
    }

    function test_v2_nestedExecChangesOwnerSetMidOuter() public {
        (MockSafeV2 s, MockTargetV2 t) = _safeWith(_owners3(), 2, false);
        bytes memory add = abi.encodeCall(MockSafeV2.addOwnerWithThreshold, (addrs[3], 2));
        bytes memory innerSigs = _packAtNonce(s, address(s), 0, add, 3, 1);
        NestingTargetV2 nt = new NestingTargetV2();
        nt.arm(s, address(s), 0, add, innerSigs);
        bytes memory outer = abi.encodeCall(NestingTargetV2.ping, ());
        assertTrue(s.execTransaction(address(nt), 0, outer, _packFor(s, address(nt), 0, outer, 3)));
        // Config was NOT frozen during the outer frame.
        assertTrue(s.isOwner(addrs[3]));
        assertEq(s.configEpoch(), 1);
        assertEq(s.nonce(), 2);
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        assertTrue(s.execTransaction(address(t), 0, ping, _packFor(s, address(t), 0, ping, 1 | 8)));
    }

    function test_v2_nestedInnerFailureBurnAccounting() public {
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        // Inner signature failure: reverts inside, burns NOTHING.
        {
            (MockSafeV2 s, MockTargetV2 t) = _safeWith(_owners3(), 2, false);
            bytes memory weakInner = _packAtNonce(s, address(t), 0, ping, 1, 1);
            NestingTargetV2 nt = new NestingTargetV2();
            nt.arm(s, address(t), 0, ping, weakInner);
            bytes memory outer = abi.encodeCall(NestingTargetV2.ping, ());
            assertTrue(s.execTransaction(address(nt), 0, outer, _packFor(s, address(nt), 0, outer, 3)));
            assertTrue(nt.innerReverted());
            assertEq(s.nonce(), 1); // outer burn only
            assertEq(t.pings(), 0);
        }
        // Inner business failure: returns false, inner nonce burned too.
        {
            (MockSafeV2 s, MockTargetV2 t) = _safeWith(_owners3(), 2, false);
            bytes memory boom = abi.encodeCall(MockTargetV2.boom, ());
            bytes memory innerSigs = _packAtNonce(s, address(t), 0, boom, 3, 1);
            NestingTargetV2 nt = new NestingTargetV2();
            nt.arm(s, address(t), 0, boom, innerSigs);
            bytes memory outer = abi.encodeCall(NestingTargetV2.ping, ());
            assertTrue(s.execTransaction(address(nt), 0, outer, _packFor(s, address(nt), 0, outer, 3)));
            assertTrue(nt.innerReturned());
            assertFalse(nt.innerSuccess());
            assertEq(s.nonce(), 2); // both layers burned
            assertEq(t.pings(), 0);
        }
    }

    // ---------- V2 D: approved-hash / EIP-1271 identity ----------

    function _walletSafe() internal returns (MockSafeV2 s, MockTargetV2 t, Mock1271WalletV2 wallet) {
        wallet = new Mock1271WalletV2(addrs[4]);
        address[] memory owners = new address[](3);
        owners[0] = address(wallet);
        owners[1] = addrs[0];
        owners[2] = addrs[1];
        (s, t) = _safeWith(owners, 2, false);
    }

    function _walletPingSigs(MockSafeV2 s, MockTargetV2 t, Mock1271WalletV2 wallet)
        internal
        view
        returns (bytes memory)
    {
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes32 txHash = s.getTransactionHash(address(t), 0, ping, s.nonce());
        bytes memory walletSig = _ecEntry(pks[4], txHash);
        bytes memory entries =
            _sorted2(address(wallet), _contractEntry(address(wallet), 130), addrs[0], _ecEntry(pks[0], txHash));
        return abi.encodePacked(entries, _dyn(walletSig));
    }

    function test_v2_contractSignerCountsAndFailureModes() public {
        (MockSafeV2 s, MockTargetV2 t, Mock1271WalletV2 wallet) = _walletSafe();
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory sigs = _walletPingSigs(s, t, wallet);
        // Wrong magic and reverting wallet both reject, burn nothing.
        wallet.setAccept(false);
        vm.expectRevert(MockSafeV2.ContractSignatureInvalid.selector);
        s.execTransaction(address(t), 0, ping, sigs);
        wallet.setAccept(true);
        wallet.setRevertMode(true);
        vm.expectRevert(MockSafeV2.ContractSignatureInvalid.selector);
        s.execTransaction(address(t), 0, ping, sigs);
        wallet.setRevertMode(false);
        assertEq(s.nonce(), 0);
        // Valid 1271 + ECDSA, ascending across types: lands.
        assertTrue(s.execTransaction(address(t), 0, ping, sigs));
        assertEq(t.pings(), 1);
        // Non-owner contract with a VALID 1271 answer still rejects:
        // authentication is not membership.
        Mock1271WalletV2 outsider = new Mock1271WalletV2(addrs[4]);
        bytes32 txHash = s.getTransactionHash(address(t), 0, ping, s.nonce());
        bytes memory entries =
            _sorted2(address(outsider), _contractEntry(address(outsider), 130), addrs[0], _ecEntry(pks[0], txHash));
        bytes memory badSigs = abi.encodePacked(entries, _dyn(_ecEntry(pks[4], txHash)));
        vm.expectRevert(MockSafeV2.InvalidSigner.selector);
        s.execTransaction(address(t), 0, ping, badSigs);
    }

    function test_v2_contractSignerRemovedMembershipCurrent() public {
        (MockSafeV2 s, MockTargetV2 t, Mock1271WalletV2 wallet) = _walletSafe();
        bytes memory remove = abi.encodeCall(MockSafeV2.removeOwner, (s.SENTINEL(), address(wallet), 2));
        bytes32 removeHash = s.getTransactionHash(address(s), 0, remove, s.nonce());
        bytes memory entries =
            _sorted2(address(wallet), _contractEntry(address(wallet), 130), addrs[0], _ecEntry(pks[0], removeHash));
        bytes memory removeSigs = abi.encodePacked(entries, _dyn(_ecEntry(pks[4], removeHash)));
        assertTrue(s.execTransaction(address(s), 0, remove, removeSigs));
        assertFalse(s.isOwner(address(wallet)));
        // Wallet still answers validly; membership is checked CURRENT.
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory sigs = _walletPingSigs(s, t, wallet);
        vm.expectRevert(MockSafeV2.InvalidSigner.selector);
        s.execTransaction(address(t), 0, ping, sigs);
    }

    function test_v2_approvedHashBranch() public {
        (MockSafeV2 s, MockTargetV2 t) = _safeWith(_owners3(), 2, false);
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes32 txHash = s.getTransactionHash(address(t), 0, ping, s.nonce());
        bytes memory sigs = abi.encodePacked(_approvedEntry(addrs[0]), _ecEntry(pks[1], txHash));
        // No approval, caller is not the approver: reject.
        vm.expectRevert(MockSafeV2.InvalidSigner.selector);
        s.execTransaction(address(t), 0, ping, sigs);
        // Attacker approving cannot approve AS the owner.
        vm.prank(addrs[3]);
        s.approveHash(txHash);
        vm.expectRevert(MockSafeV2.InvalidSigner.selector);
        s.execTransaction(address(t), 0, ping, sigs);
        // Approval for a DIFFERENT hash does not count.
        vm.prank(addrs[0]);
        s.approveHash(keccak256("other"));
        vm.expectRevert(MockSafeV2.InvalidSigner.selector);
        s.execTransaction(address(t), 0, ping, sigs);
        // Owner approves this hash: lands.
        vm.prank(addrs[0]);
        s.approveHash(txHash);
        assertTrue(s.execTransaction(address(t), 0, ping, sigs));
        assertEq(t.pings(), 1);
        // Safe semantics pinned: caller IS approver needs no prior record.
        (MockSafeV2 s2, MockTargetV2 t2) = _safeWith(_owners3(), 2, false);
        bytes32 hash2 = s2.getTransactionHash(address(t2), 0, ping, s2.nonce());
        bytes memory sigs2 = abi.encodePacked(_approvedEntry(addrs[0]), _ecEntry(pks[1], hash2));
        vm.prank(addrs[0]);
        assertTrue(s2.execTransaction(address(t2), 0, ping, sigs2));
    }

    function test_v2_approvedHashStaleAfterRemoval() public {
        (MockSafeV2 s, MockTargetV2 t) = _safeWith(_owners3(), 2, false);
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        // Business tx pre-signed for nonce 1 via owner 0's approval.
        bytes32 futureHash = s.getTransactionHash(address(t), 0, ping, 1);
        vm.prank(addrs[0]);
        s.approveHash(futureHash);
        bytes memory sigs = abi.encodePacked(_approvedEntry(addrs[0]), _ecEntry(pks[1], futureHash));
        // Remove owner 0 at nonce 0.
        bytes memory remove = abi.encodeCall(MockSafeV2.removeOwner, (s.SENTINEL(), addrs[0], 2));
        assertTrue(s.execTransaction(address(s), 0, remove, _packFor(s, address(s), 0, remove, 3)));
        // Approval record persists, membership does not: reject.
        assertEq(s.approvedHashes(addrs[0], futureHash), 1);
        vm.expectRevert(MockSafeV2.InvalidSigner.selector);
        s.execTransaction(address(t), 0, ping, sigs);
        assertEq(t.pings(), 0);
    }

    function test_v2_crossTypeOrderAndDuplicateIdentity() public {
        (MockSafeV2 s, MockTargetV2 t) = _safeWith(_owners3(), 2, false);
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes32 txHash = s.getTransactionHash(address(t), 0, ping, s.nonce());
        vm.prank(addrs[0]);
        s.approveHash(txHash);
        // Same identity via approved-hash AND ecrecover: duplicate.
        bytes memory dupA = abi.encodePacked(_approvedEntry(addrs[0]), _ecEntry(pks[0], txHash));
        vm.expectRevert(MockSafeV2.SignerOrder.selector);
        s.execTransaction(address(t), 0, ping, dupA);
        bytes memory dupB = abi.encodePacked(_ecEntry(pks[0], txHash), _approvedEntry(addrs[0]));
        vm.expectRevert(MockSafeV2.SignerOrder.selector);
        s.execTransaction(address(t), 0, ping, dupB);
        // Descending across types (owner 1 ECDSA before owner 0 approved).
        bytes memory descending = abi.encodePacked(_ecEntry(pks[1], txHash), _approvedEntry(addrs[0]));
        vm.expectRevert(MockSafeV2.SignerOrder.selector);
        s.execTransaction(address(t), 0, ping, descending);
        // Unknown signature type rejects outright.
        bytes memory badType =
            abi.encodePacked(_approvedEntry(addrs[0]), bytes32(uint256(1)), bytes32(uint256(2)), uint8(29));
        vm.expectRevert(MockSafeV2.InvalidSignatureType.selector);
        s.execTransaction(address(t), 0, ping, badType);
        assertEq(s.nonce(), 0);
        // Correct ascending mixed-type order lands.
        bytes memory good = abi.encodePacked(_approvedEntry(addrs[0]), _ecEntry(pks[1], txHash));
        assertTrue(s.execTransaction(address(t), 0, ping, good));
    }

    function test_v2_1271StaticcallNotDeterministic() public {
        (MockSafeV2 s, MockTargetV2 t, Mock1271WalletV2 wallet) = _walletSafe();
        bytes memory ping = abi.encodeCall(MockTargetV2.ping, ());
        bytes memory sigs = _walletPingSigs(s, t, wallet);
        bytes32 txHash = s.getTransactionHash(address(t), 0, ping, s.nonce());
        s.checkSignatures(txHash, sigs); // passes now
        wallet.setAccept(false); // state flips before exec
        vm.expectRevert(MockSafeV2.ContractSignatureInvalid.selector);
        s.execTransaction(address(t), 0, ping, sigs);
        wallet.setAccept(true);
        assertTrue(s.execTransaction(address(t), 0, ping, sigs)); // same bytes land
        assertEq(t.pings(), 1);
    }
}
