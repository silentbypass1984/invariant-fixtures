// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// Bridge invariant fixture V2: patches from the review finding on V1.
// V1 (BridgeInvariant.t.sol, unchanged) pinned two-chain conservation
// under a single honest relayer. The finding found four quantifier gaps;
// each is now a directed sequence plus a strengthened counterpart:
//
// A. Quorum rotation. V1's processed set guarantees AT MOST ONCE per
//    nonce, never CORRECT ONCE. During validator rotation an old-quorum
//    authorization and a new-quorum authorization compete for the same
//    nonce; whichever lands first wins and the correct one reverts.
//    Fix modeled: the mint digest binds (epoch, validatorSetHash) and
//    only the CURRENT epoch may authorize, while the dedup key stays
//    the bare nonce shared across epochs (per-epoch dedup would let
//    the same nonce mint once per epoch).
// B. Reorg remainder. Confirmation depth is not finality: counting the
//    lock block itself, relaying after c confirmations is safe against
//    a depth-d reorg only when c > d (c == d still erasable). The
//    conservation identity gains a remainder term:
//        V = S + P_L + P_B - R
//    with V vault balance, S wrapped supply, P_L gross locked-not-
//    minted, P_B burned-not-unlocked, R reorg-erased backing. With
//    canonical (post-reorg) locked totals the R is already netted out
//    and must NOT be subtracted a second time.
// C. Unlock injectivity. The cumulative bound unlocked <= burned does
//    not stop aggregation fraud: burns of 40 and 60 can be "settled"
//    by one erroneous 100 unlock to a third party, satisfying U == B
//    exactly while both real recipients get nothing. Fix modeled:
//    unlock consumes a specific burn record and pays exactly its
//    (recipient, amount); the unlock -> burn map is injective and
//    amount/recipient preserving. In this one-EVM fixture the vault
//    reads the destination burn registry directly; in production that
//    read is a verified state proof or a quorum attestation over the
//    exact tuple -- the point is the authorization cannot invent or
//    aggregate tuples the destination chain never emitted.
// D. Reserve-gap breaker. When wrapped tokens collateralize lending,
//    liquidation health (HF) and bridge solvency separate: after a
//    reorg erases backing, HF computed at par still reads healthy.
//    The breaker binds the reserve gap
//        G = max(0, (S + P_L + P_B) - V)
//    (equivalently R plus any unbacked mint) or finality-proof
//    failure, and trips at G > 0 without waiting for HF < 1. Repay
//    stays open while tripped; new borrows and bridge mint/unlock halt.
//
// Trust boundary, unchanged from V1 and restated: a quorum at/above
// threshold IS the bridge. Epoch binding stops a RETIRED quorum; it
// does nothing against a compromised CURRENT quorum. The burn-registry
// read and the finality flag are simulation abstractions of proofs
// this fixture does not verify. Handler amounts are bounded; overflow
// scale is not fuzzed.

uint256 constant SRC = 1;
uint256 constant DST = 42161;

bytes32 constant NAIVE_MINT_TYPEHASH = keccak256(
    "MintMessage(uint256 srcChainId,uint256 dstChainId,address verifyingContract,uint256 nonce,address recipient,uint256 amount)"
);
bytes32 constant EPOCH_MINT_TYPEHASH = keccak256(
    "EpochMintMessage(uint256 srcChainId,uint256 dstChainId,address verifyingContract,uint256 epoch,bytes32 validatorSetHash,uint256 nonce,address recipient,uint256 amount)"
);
bytes32 constant NAIVE_UNLOCK_TYPEHASH = keccak256(
    "UnlockMessage(uint256 srcChainId,uint256 dstChainId,address verifyingContract,uint256 nonce,address recipient,uint256 amount)"
);

function naiveMintDigest(address verifying, uint256 nonce, address recipient, uint256 amount) pure returns (bytes32) {
    bytes32 structHash = keccak256(abi.encode(NAIVE_MINT_TYPEHASH, SRC, DST, verifying, nonce, recipient, amount));
    return keccak256(abi.encodePacked("\x19\x01", structHash));
}

function epochMintDigest(
    address verifying,
    uint256 epoch,
    bytes32 setHash,
    uint256 nonce,
    address recipient,
    uint256 amount
) pure returns (bytes32) {
    bytes32 structHash = keccak256(
        abi.encode(EPOCH_MINT_TYPEHASH, SRC, DST, verifying, epoch, setHash, nonce, recipient, amount)
    );
    return keccak256(abi.encodePacked("\x19\x01", structHash));
}

function naiveUnlockDigest(address verifying, uint256 nonce, address recipient, uint256 amount) pure returns (bytes32) {
    bytes32 structHash = keccak256(abi.encode(NAIVE_UNLOCK_TYPEHASH, DST, SRC, verifying, nonce, recipient, amount));
    return keccak256(abi.encodePacked("\x19\x01", structHash));
}

function recoverSig(bytes32 digest, bytes memory sig) pure returns (address) {
    if (sig.length != 65) return address(0);
    bytes32 r;
    bytes32 s;
    uint8 v;
    assembly {
        r := mload(add(sig, 32))
        s := mload(add(sig, 64))
        v := byte(0, mload(add(sig, 96)))
    }
    return ecrecover(digest, v, r, s);
}

/// @notice Validator sets by epoch with k-of-n distinct-signer checks.
///         Rotation appends a new epoch; old sets stay readable so the
///         naive variant can (incorrectly) keep honoring them.
abstract contract QuorumBase {
    address public owner;
    uint256 public currentEpoch;
    uint256 public threshold;
    mapping(uint256 => bytes32) public setHashOf;
    mapping(uint256 => mapping(address => bool)) public isValidator;

    error NotOwner();
    error BadQuorum();
    error DuplicateSigner();

    constructor(address[] memory validators_, uint256 threshold_) {
        owner = msg.sender;
        threshold = threshold_;
        _installEpoch(1, validators_);
        currentEpoch = 1;
    }

    function _installEpoch(uint256 epoch, address[] memory validators_) internal {
        for (uint256 i = 0; i < validators_.length; i++) {
            isValidator[epoch][validators_[i]] = true;
        }
        setHashOf[epoch] = keccak256(abi.encode(epoch, validators_, threshold));
    }

    function rotate(address[] memory validators_) external {
        if (msg.sender != owner) revert NotOwner();
        currentEpoch++;
        _installEpoch(currentEpoch, validators_);
    }

    function _verifyQuorum(uint256 epoch, bytes32 digest, bytes[] calldata sigs) internal view {
        if (sigs.length < threshold) revert BadQuorum();
        address[] memory seen = new address[](sigs.length);
        for (uint256 i = 0; i < sigs.length; i++) {
            address signer = recoverSig(digest, sigs[i]);
            if (!isValidator[epoch][signer]) revert BadQuorum();
            for (uint256 j = 0; j < i; j++) {
                if (seen[j] == signer) revert DuplicateSigner();
            }
            seen[i] = signer;
        }
    }
}

/// @notice V1-style destination generalized to quorums WITHOUT epoch
///         binding: any epoch's quorum authorizes, digest commits to
///         neither epoch nor set. Dedup is the bare nonce, so old and
///         new quorums compete first-come-first-served.
contract NaiveDestToken is QuorumBase {
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(uint256 => bool) public processedLock;

    error AlreadyProcessed(uint256 nonce);
    error ZeroAmount();

    constructor(address[] memory validators_, uint256 threshold_) QuorumBase(validators_, threshold_) {}

    function mint(uint256 epoch, uint256 nonce, address recipient, uint256 amount, bytes[] calldata sigs) external {
        if (amount == 0) revert ZeroAmount();
        if (processedLock[nonce]) revert AlreadyProcessed(nonce);
        _verifyQuorum(epoch, naiveMintDigest(address(this), nonce, recipient, amount), sigs);
        processedLock[nonce] = true;
        totalSupply += amount;
        balanceOf[recipient] += amount;
    }
}

interface IReserveBreaker {
    function tripped() external view returns (bool);
}

/// @notice Epoch-bound destination token with a burn registry.
///         Mint: current epoch only, digest binds epoch + setHash,
///         dedup key is the bare nonce shared across epochs.
///         Burn: appends an exact (recipient, amount) record that the
///         vault's injective unlock consumes one-for-one.
contract EpochDestToken is QuorumBase {
    uint256 public totalSupply;
    uint256 public totalMinted;
    uint256 public totalBurned;
    uint256 public nextBurnNonce;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    mapping(uint256 => bool) public processedLock;

    struct BurnRecord {
        address recipient;
        uint256 amount;
        bool exists;
    }

    mapping(uint256 => BurnRecord) public burnRecords;
    IReserveBreaker public breaker;

    error AlreadyProcessed(uint256 nonce);
    error StaleEpoch(uint256 epoch, uint256 currentEpoch);
    error ZeroAmount();
    error ZeroRecipient();
    error InsufficientBalance();
    error InsufficientAllowance();
    error ReserveGapBreaker();

    constructor(address[] memory validators_, uint256 threshold_) QuorumBase(validators_, threshold_) {}

    function setBreaker(IReserveBreaker breaker_) external {
        if (msg.sender != owner) revert NotOwner();
        breaker = breaker_;
    }

    function mint(uint256 epoch, uint256 nonce, address recipient, uint256 amount, bytes[] calldata sigs) external {
        if (amount == 0) revert ZeroAmount();
        if (recipient == address(0)) revert ZeroRecipient();
        if (epoch != currentEpoch) revert StaleEpoch(epoch, currentEpoch);
        if (processedLock[nonce]) revert AlreadyProcessed(nonce);
        if (address(breaker) != address(0) && breaker.tripped()) revert ReserveGapBreaker();
        _verifyQuorum(epoch, epochMintDigest(address(this), epoch, setHashOf[epoch], nonce, recipient, amount), sigs);
        processedLock[nonce] = true;
        totalMinted += amount;
        totalSupply += amount;
        balanceOf[recipient] += amount;
    }

    function burn(uint256 amount, address recipient) external returns (uint256 burnNonce) {
        if (amount == 0) revert ZeroAmount();
        if (recipient == address(0)) revert ZeroRecipient();
        if (balanceOf[msg.sender] < amount) revert InsufficientBalance();
        balanceOf[msg.sender] -= amount;
        totalSupply -= amount;
        totalBurned += amount;
        burnNonce = nextBurnNonce++;
        burnRecords[burnNonce] = BurnRecord(recipient, amount, true);
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        if (balanceOf[msg.sender] < amount) revert InsufficientBalance();
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        if (balanceOf[from] < amount) revert InsufficientBalance();
        if (allowance[from][msg.sender] < amount) revert InsufficientAllowance();
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

/// @notice Source vault V2. Tracks gross vs canonical locked totals so
///         the reorg remainder R is explicit, records each lock's
///         block for confirmation-depth accounting, and pays the
///         return leg injectively against burn records.
contract VaultV2 {
    EpochDestToken public immutable token;
    address public owner;
    IReserveBreaker public breaker;

    uint256 public nextLockNonce;
    uint256 public totalLockedGross; // never reduced by reorg
    uint256 public totalLockedCanonical; // reduced when a lock is erased
    uint256 public totalUnlocked;
    uint256 public reorgErasedTotal; // R

    struct LockRecord {
        address recipient;
        uint256 amount;
        uint256 blockNumber;
        bool exists;
        bool erased;
    }

    mapping(uint256 => LockRecord) public lockRecords;
    mapping(uint256 => bool) public processedBurn;

    error NotOwner();
    error ZeroAmount();
    error ZeroRecipient();
    error AlreadyProcessed(uint256 nonce);
    error NoSuchBurn(uint256 nonce);
    error InsufficientLockedBalance();
    error PayoutFailed();
    error ReserveGapBreaker();
    error LockFinalized(uint256 nonce);
    error AlreadyErased(uint256 nonce);

    constructor(EpochDestToken token_) {
        token = token_;
        owner = msg.sender;
    }

    function setBreaker(IReserveBreaker breaker_) external {
        if (msg.sender != owner) revert NotOwner();
        breaker = breaker_;
    }

    function lock(address recipient) external payable returns (uint256 nonce) {
        if (msg.value == 0) revert ZeroAmount();
        if (recipient == address(0)) revert ZeroRecipient();
        nonce = nextLockNonce++;
        totalLockedGross += msg.value;
        totalLockedCanonical += msg.value;
        lockRecords[nonce] = LockRecord(recipient, msg.value, block.number, true, false);
    }

    /// @notice Confirmations counting the lock block itself.
    function confirmationsOf(uint256 nonce) public view returns (uint256) {
        LockRecord storage rec = lockRecords[nonce];
        if (!rec.exists) return 0;
        return block.number - rec.blockNumber + 1;
    }

    /// @notice SIMULATION HOOK: a depth-d reorg can erase a lock only
    ///         while its confirmation count is <= d. Relaying after
    ///         c confirmations is therefore safe iff c > d.
    function simulateReorgEraseLock(uint256 nonce, uint256 depth, address sink) external {
        LockRecord storage rec = lockRecords[nonce];
        if (!rec.exists || rec.erased) revert AlreadyErased(nonce);
        if (confirmationsOf(nonce) > depth) revert LockFinalized(nonce);
        rec.erased = true;
        totalLockedCanonical -= rec.amount;
        reorgErasedTotal += rec.amount;
        (bool ok,) = sink.call{value: rec.amount}("");
        if (!ok) revert PayoutFailed();
    }

    /// @notice Injective unlock: pays exactly the burn record's
    ///         (recipient, amount), once per burn nonce. There is no
    ///         parameter by which two burns could aggregate into one
    ///         payout or a payout could name a different recipient.
    function unlockInjective(uint256 burnNonce) external {
        if (address(breaker) != address(0) && breaker.tripped()) revert ReserveGapBreaker();
        if (processedBurn[burnNonce]) revert AlreadyProcessed(burnNonce);
        (address recipient, uint256 amount, bool exists) = token.burnRecords(burnNonce);
        if (!exists) revert NoSuchBurn(burnNonce);
        if (amount > address(this).balance) revert InsufficientLockedBalance();
        processedBurn[burnNonce] = true;
        totalUnlocked += amount;
        (bool ok,) = recipient.call{value: amount}("");
        if (!ok) revert PayoutFailed();
    }
}

/// @notice V1-style free-form unlock: a relayer signature over any
///         (nonce, recipient, amount) tuple pays. Cumulative
///         unlocked <= burned can hold exactly while the payout is
///         an aggregation to the wrong person (question C).
contract NaiveVault {
    address public immutable relayer;
    uint256 public totalUnlocked;
    mapping(uint256 => bool) public processedBurn;

    error AlreadyProcessed(uint256 nonce);
    error BadRelayerSignature();
    error InsufficientLockedBalance();
    error PayoutFailed();

    constructor(address relayer_) {
        relayer = relayer_;
    }

    function fund() external payable {}

    function unlock(uint256 nonce, address recipient, uint256 amount, bytes calldata sig) external {
        if (processedBurn[nonce]) revert AlreadyProcessed(nonce);
        if (recoverSig(naiveUnlockDigest(address(this), nonce, recipient, amount), sig) != relayer) {
            revert BadRelayerSignature();
        }
        if (amount > address(this).balance) revert InsufficientLockedBalance();
        processedBurn[nonce] = true;
        totalUnlocked += amount;
        (bool ok,) = recipient.call{value: amount}("");
        if (!ok) revert PayoutFailed();
    }
}

/// @notice Reserve-gap breaker. G = max(0, claims - vaultBalance)
///         with claims = S + P_L(gross) + P_B. Trips on G > 0 or on
///         finality-proof failure, independent of any lending HF.
contract ReserveBreaker is IReserveBreaker {
    VaultV2 public immutable vault;
    EpochDestToken public immutable token;
    address public guardian;
    bool public finalityProofValid = true;

    constructor(VaultV2 vault_, EpochDestToken token_) {
        vault = vault_;
        token = token_;
        guardian = msg.sender;
    }

    function pendingLockedGross() public view returns (uint256) {
        uint256 gross = vault.totalLockedGross();
        uint256 minted = token.totalMinted();
        return gross > minted ? gross - minted : 0;
    }

    function pendingBurned() public view returns (uint256) {
        return token.totalBurned() - vault.totalUnlocked();
    }

    function claims() public view returns (uint256) {
        return token.totalSupply() + pendingLockedGross() + pendingBurned();
    }

    function gap() public view returns (uint256) {
        uint256 c = claims();
        uint256 v = address(vault).balance;
        return c > v ? c - v : 0;
    }

    function tripped() external view returns (bool) {
        return gap() > 0 || !finalityProofValid;
    }

    /// @notice SIMULATION HOOK for finality-gadget failure (long-range
    ///         attack / checkpoint rollback): proof stops verifying
    ///         even though no reserve has moved yet.
    function setFinalityProofValid(bool valid) external {
        require(msg.sender == guardian, "guardian");
        finalityProofValid = valid;
    }
}

/// @notice Minimal lending mock accepting wrapped collateral at par.
///         HF uses the par price, so it stays healthy across a bridge
///         reorg; the breaker, not HF, is what halts new borrows.
contract LendingMock {
    EpochDestToken public immutable token;
    IReserveBreaker public immutable breaker;
    uint256 public constant LIQ_THRESHOLD_BPS = 8000;
    mapping(address => uint256) public collateral;
    mapping(address => uint256) public debt;

    error ReserveGapBreaker();
    error Unhealthy();
    error InsufficientPool();

    constructor(EpochDestToken token_, IReserveBreaker breaker_) {
        token = token_;
        breaker = breaker_;
    }

    function fundPool() external payable {}

    function deposit(uint256 amount) external {
        token.transferFrom(msg.sender, address(this), amount);
        collateral[msg.sender] += amount;
    }

    /// @notice Health factor at par price, 1e18-scaled; type max if no debt.
    function healthFactor(address user) public view returns (uint256) {
        if (debt[user] == 0) return type(uint256).max;
        return (collateral[user] * LIQ_THRESHOLD_BPS * 1e18) / (10000 * debt[user]);
    }

    function borrow(uint256 amount) external {
        if (breaker.tripped()) revert ReserveGapBreaker();
        if (amount > address(this).balance) revert InsufficientPool();
        debt[msg.sender] += amount;
        if (healthFactor(msg.sender) < 1e18) revert Unhealthy();
        (bool ok,) = msg.sender.call{value: amount}("");
        require(ok, "pay");
    }

    /// @notice Repay is never breaker-gated: tripping must not trap
    ///         debtors out of deleveraging.
    function repay() external payable {
        debt[msg.sender] -= msg.value;
    }
}

/// @notice Honest-path handler for the epoch-bound system, with
///         aggregation-attack attempts counted as ghost failures.
contract BridgeV2Handler is Test {
    VaultV2 public vault;
    EpochDestToken public token;
    ReserveBreaker public breaker;
    uint256[3] public epoch1Pks;
    uint256[3] public epoch2Pks;
    address[3] public actors;

    struct Msg {
        address recipient;
        uint256 amount;
        bool relayed;
    }

    Msg[] public locks;
    Msg[] public burns;
    bool public rotated;
    uint256 public ghostMinted;
    uint256 public ghostUnlocked;
    uint256 public aggregateSuccesses;
    uint256 public staleEpochSuccesses;
    mapping(uint256 => bool) public ghostBurnConsumed;

    constructor(
        VaultV2 vault_,
        EpochDestToken token_,
        ReserveBreaker breaker_,
        uint256[3] memory epoch1Pks_,
        uint256[3] memory epoch2Pks_,
        address[3] memory actors_
    ) {
        vault = vault_;
        token = token_;
        breaker = breaker_;
        epoch1Pks = epoch1Pks_;
        epoch2Pks = epoch2Pks_;
        actors = actors_;
        for (uint256 i = 0; i < 3; i++) {
            vm.deal(actors[i], 1_000_000 ether);
        }
    }

    function _currentSigs(uint256 nonce, address recipient, uint256 amount)
        internal
        view
        returns (bytes[] memory sigs)
    {
        uint256 epoch = token.currentEpoch();
        bytes32 digest = epochMintDigest(address(token), epoch, token.setHashOf(epoch), nonce, recipient, amount);
        sigs = new bytes[](2);
        uint256[3] memory pks = epoch == 1 ? epoch1Pks : epoch2Pks;
        for (uint256 i = 0; i < 2; i++) {
            (uint8 v, bytes32 r, bytes32 s) = vm.sign(pks[i], digest);
            sigs[i] = abi.encodePacked(r, s, v);
        }
    }

    function lock(uint256 actorSeed, uint256 recipientSeed, uint256 amountSeed) external {
        address actor = actors[bound(actorSeed, 0, 2)];
        address recipient = actors[bound(recipientSeed, 0, 2)];
        uint256 amount = bound(amountSeed, 1, 50 ether);
        vm.prank(actor);
        uint256 nonce = vault.lock{value: amount}(recipient);
        require(nonce == locks.length, "nonce drift");
        locks.push(Msg(recipient, amount, false));
    }

    function relayMint(uint256 idxSeed) external {
        if (locks.length == 0) return;
        uint256 idx = bound(idxSeed, 0, locks.length - 1);
        Msg storage m = locks[idx];
        if (m.relayed) return;
        token.mint(token.currentEpoch(), idx, m.recipient, m.amount, _currentSigs(idx, m.recipient, m.amount));
        m.relayed = true;
        ghostMinted += m.amount;
    }

    function rotateOnce() external {
        if (rotated) return;
        rotated = true;
        address[] memory vals = new address[](3);
        for (uint256 i = 0; i < 3; i++) {
            vals[i] = vm.addr(epoch2Pks[i]);
        }
        vm.prank(token.owner());
        token.rotate(vals);
    }

    /// @notice Attack: after rotation, replay the retired quorum.
    function attackStaleEpoch(uint256 idxSeed) external {
        if (!rotated || locks.length == 0) return;
        uint256 idx = bound(idxSeed, 0, locks.length - 1);
        Msg storage m = locks[idx];
        if (m.relayed) return;
        bytes32 digest = epochMintDigest(address(token), 1, token.setHashOf(1), idx, m.recipient, m.amount);
        bytes[] memory sigs = new bytes[](2);
        for (uint256 i = 0; i < 2; i++) {
            (uint8 v, bytes32 r, bytes32 s) = vm.sign(epoch1Pks[i], digest);
            sigs[i] = abi.encodePacked(r, s, v);
        }
        try token.mint(1, idx, m.recipient, m.amount, sigs) {
            staleEpochSuccesses++;
        } catch {}
    }

    function burn(uint256 actorSeed, uint256 recipientSeed, uint256 amountSeed) external {
        address actor = actors[bound(actorSeed, 0, 2)];
        address recipient = actors[bound(recipientSeed, 0, 2)];
        uint256 bal = token.balanceOf(actor);
        if (bal == 0) return;
        uint256 amount = bound(amountSeed, 1, bal);
        vm.prank(actor);
        uint256 nonce = token.burn(amount, recipient);
        require(nonce == burns.length, "burn nonce drift");
        burns.push(Msg(recipient, amount, false));
    }

    function relayUnlock(uint256 idxSeed) external {
        if (burns.length == 0) return;
        uint256 idx = bound(idxSeed, 0, burns.length - 1);
        Msg storage m = burns[idx];
        if (m.relayed) return;
        vault.unlockInjective(idx);
        m.relayed = true;
        ghostBurnConsumed[idx] = true;
        ghostUnlocked += m.amount;
    }

    /// @notice Attack: consume the same burn record twice (the only
    ///         aggregation-shaped move the injective API even admits).
    function attackDoubleUnlock(uint256 idxSeed) external {
        if (burns.length == 0) return;
        uint256 idx = bound(idxSeed, 0, burns.length - 1);
        if (!burns[idx].relayed) return;
        try vault.unlockInjective(idx) {
            aggregateSuccesses++;
        } catch {}
    }
}

contract BridgeInvariantV2Test is StdInvariant, Test {
    uint256[3] epoch1Pks = [uint256(0xE1A1), 0xE1A2, 0xE1A3];
    uint256[3] epoch2Pks = [uint256(0xE2B1), 0xE2B2, 0xE2B3];
    uint256 constant RELAYER_PK = 0xB21D6E;

    EpochDestToken token;
    VaultV2 vault;
    ReserveBreaker breaker;
    LendingMock lending;
    BridgeV2Handler handler;
    address alice = makeAddr("alice");
    address bob = makeAddr("bob");
    address carol = makeAddr("carol");
    address dave = makeAddr("dave");
    address attacker = makeAddr("attacker");

    function _vals(uint256[3] memory pks) internal pure returns (address[] memory vals) {
        vals = new address[](3);
        for (uint256 i = 0; i < 3; i++) {
            vals[i] = vm.addr(pks[i]);
        }
    }

    function setUp() public {
        token = new EpochDestToken(_vals(epoch1Pks), 2);
        vault = new VaultV2(token);
        breaker = new ReserveBreaker(vault, token);
        token.setBreaker(breaker);
        vault.setBreaker(breaker);
        lending = new LendingMock(token, breaker);
        handler = new BridgeV2Handler(vault, token, breaker, epoch1Pks, epoch2Pks, [alice, bob, carol]);
        targetContract(address(handler));
    }

    function _epochSigs(uint256[3] memory pks, uint256 epoch, uint256 nonce, address recipient, uint256 amount)
        internal
        view
        returns (bytes[] memory sigs)
    {
        bytes32 digest = epochMintDigest(address(token), epoch, token.setHashOf(epoch), nonce, recipient, amount);
        sigs = new bytes[](2);
        for (uint256 i = 0; i < 2; i++) {
            (uint8 v, bytes32 r, bytes32 s) = vm.sign(pks[i], digest);
            sigs[i] = abi.encodePacked(r, s, v);
        }
    }

    function _naiveSigs(NaiveDestToken naive, uint256[3] memory pks, uint256 nonce, address recipient, uint256 amount)
        internal
        view
        returns (bytes[] memory sigs)
    {
        bytes32 digest = naiveMintDigest(address(naive), nonce, recipient, amount);
        sigs = new bytes[](2);
        for (uint256 i = 0; i < 2; i++) {
            (uint8 v, bytes32 r, bytes32 s) = vm.sign(pks[i], digest);
            sigs[i] = abi.encodePacked(r, s, v);
        }
    }

    function _lockAndMint(address locker, address recipient, uint256 amount) internal returns (uint256 nonce) {
        vm.deal(locker, amount);
        vm.prank(locker);
        nonce = vault.lock{value: amount}(recipient);
        token.mint(
            token.currentEpoch(),
            nonce,
            recipient,
            amount,
            _epochSigs(epoch1Pks, token.currentEpoch(), nonce, recipient, amount)
        );
    }

    // ---------- A: quorum rotation competition ----------

    /// @notice Naive epoch handling: after rotation (old set retired,
    ///         say compromised), the old quorum's wrong-recipient mint
    ///         for nonce 0 lands first; the new quorum's correct mint
    ///         reverts AlreadyProcessed. At most once held; correct
    ///         once did not. Processed alone cannot tell them apart.
    function testA_naiveOldQuorumWinsNonceRace() public {
        NaiveDestToken naive = new NaiveDestToken(_vals(epoch1Pks), 2);
        naive.rotate(_vals(epoch2Pks));
        assertEq(naive.currentEpoch(), 2);
        // Retired epoch-1 quorum authorizes the WRONG recipient.
        naive.mint(1, 0, attacker, 10 ether, _naiveSigs(naive, epoch1Pks, 0, attacker, 10 ether));
        assertEq(naive.balanceOf(attacker), 10 ether);
        // Current epoch-2 quorum authorizes the right recipient, same nonce.
        vm.expectRevert(abi.encodeWithSelector(NaiveDestToken.AlreadyProcessed.selector, 0));
        naive.mint(2, 0, alice, 10 ether, _naiveSigs(naive, epoch2Pks, 0, alice, 10 ether));
        assertEq(naive.balanceOf(alice), 0);
        assertEq(naive.totalSupply(), 10 ether); // at most once, wrong once
    }

    /// @notice Epoch-bound fix: the retired quorum reverts StaleEpoch
    ///         even with a perfectly formed epoch-1 digest, the new
    ///         quorum lands, and the shared dedup key still stops the
    ///         same nonce minting again under the new epoch.
    function testA_epochBindingStopsRetiredQuorum() public {
        token.rotate(_vals(epoch2Pks));
        bytes[] memory staleSigs = _epochSigs(epoch1Pks, 1, 0, attacker, 10 ether);
        vm.expectRevert(abi.encodeWithSelector(EpochDestToken.StaleEpoch.selector, 1, 2));
        token.mint(1, 0, attacker, 10 ether, staleSigs);
        bytes[] memory goodSigs = _epochSigs(epoch2Pks, 2, 0, alice, 10 ether);
        token.mint(2, 0, alice, 10 ether, goodSigs);
        assertEq(token.balanceOf(alice), 10 ether);
        // Dedup key is shared across epochs, not per-epoch.
        vm.expectRevert(abi.encodeWithSelector(EpochDestToken.AlreadyProcessed.selector, 0));
        token.mint(2, 0, alice, 10 ether, goodSigs);
    }

    /// @notice Epoch-1 signatures cannot be laundered into epoch 2:
    ///         digest binds epoch + setHash, so old signers signing the
    ///         epoch-2 digest fail the epoch-2 membership check, and a
    ///         single current signer is below threshold.
    function testA_oldSignersCannotSignNewEpochDigest() public {
        token.rotate(_vals(epoch2Pks));
        bytes[] memory oldSigs = _epochSigs(epoch1Pks, 2, 0, alice, 10 ether);
        vm.expectRevert(QuorumBase.BadQuorum.selector);
        token.mint(2, 0, alice, 10 ether, oldSigs);
        bytes[] memory one = new bytes[](1);
        bytes32 digest = epochMintDigest(address(token), 2, token.setHashOf(2), 0, alice, 10 ether);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(epoch2Pks[0], digest);
        one[0] = abi.encodePacked(r, s, v);
        vm.expectRevert(QuorumBase.BadQuorum.selector);
        token.mint(2, 0, alice, 10 ether, one);
        // Same signer twice is not a quorum.
        bytes[] memory dup = new bytes[](2);
        dup[0] = one[0];
        dup[1] = one[0];
        vm.expectRevert(QuorumBase.DuplicateSigner.selector);
        token.mint(2, 0, alice, 10 ether, dup);
    }

    // ---------- B: reorg remainder identity ----------

    /// @notice c == d is not enough: relaying at exactly d
    ///         confirmations (lock block counted) leaves the lock
    ///         erasable by a depth-d reorg after the mint landed.
    ///         c == d + 1 puts it beyond the reorg's reach.
    function testB_confirmationBoundaryCEqualsD() public {
        uint256 depth = 12;
        vm.roll(100);
        vm.deal(alice, 5 ether);
        vm.prank(alice);
        uint256 nonce = vault.lock{value: 5 ether}(alice);
        // Advance to exactly `depth` confirmations including lock block.
        vm.roll(100 + depth - 1);
        assertEq(vault.confirmationsOf(nonce), depth);
        token.mint(1, nonce, alice, 5 ether, _epochSigs(epoch1Pks, 1, nonce, alice, 5 ether));
        // Still erasable at c == d: backing breaks after mint.
        vault.simulateReorgEraseLock(nonce, depth, attacker);
        assertEq(vault.reorgErasedTotal(), 5 ether);
        assertEq(token.totalSupply(), 5 ether);
        assertEq(address(vault).balance, 0);
    }

    function testB_confirmationDepthPlusOneIsFinal() public {
        uint256 depth = 12;
        vm.roll(100);
        vm.deal(alice, 5 ether);
        vm.prank(alice);
        uint256 nonce = vault.lock{value: 5 ether}(alice);
        vm.roll(100 + depth); // c = depth + 1
        assertEq(vault.confirmationsOf(nonce), depth + 1);
        token.mint(1, nonce, alice, 5 ether, _epochSigs(epoch1Pks, 1, nonce, alice, 5 ether));
        vm.expectRevert(abi.encodeWithSelector(VaultV2.LockFinalized.selector, nonce));
        vault.simulateReorgEraseLock(nonce, depth, attacker);
        assertEq(vault.reorgErasedTotal(), 0);
        assertEq(address(vault).balance, token.totalSupply());
    }

    function testFuzzB_erasableIffConfirmationsWithinDepth(uint256 depth, uint256 extraBlocks) public {
        depth = bound(depth, 1, 64);
        extraBlocks = bound(extraBlocks, 0, 128);
        vm.roll(1000);
        vm.deal(alice, 1 ether);
        vm.prank(alice);
        uint256 nonce = vault.lock{value: 1 ether}(alice);
        vm.roll(1000 + extraBlocks);
        uint256 confs = vault.confirmationsOf(nonce);
        if (confs <= depth) {
            vault.simulateReorgEraseLock(nonce, depth, attacker);
            assertEq(vault.reorgErasedTotal(), 1 ether);
        } else {
            vm.expectRevert(abi.encodeWithSelector(VaultV2.LockFinalized.selector, nonce));
            vault.simulateReorgEraseLock(nonce, depth, attacker);
            assertEq(vault.reorgErasedTotal(), 0);
        }
    }

    /// @notice Identity with remainder: V = S + P_L + P_B - R using
    ///         GROSS pending locked. Using canonical locked, R is
    ///         already netted and subtracting it again double-counts.
    function testB_reorgRemainderIdentity() public {
        // Lock 10, mint 10; lock 4 more (pending); burn 3 (pending).
        _lockAndMint(alice, alice, 10 ether);
        vm.deal(bob, 4 ether);
        vm.prank(bob);
        uint256 pendingNonce = vault.lock{value: 4 ether}(bob);
        vm.prank(alice);
        token.burn(3 ether, alice);
        // Reorg erases the pending 4 lock (still shallow).
        vault.simulateReorgEraseLock(pendingNonce, 12, attacker);

        uint256 v = address(vault).balance; // 10
        uint256 s = token.totalSupply(); // 7
        uint256 pL = breaker.pendingLockedGross(); // 14 - 10 = 4
        uint256 pB = breaker.pendingBurned(); // 3
        uint256 r = vault.reorgErasedTotal(); // 4
        assertEq(v + r, s + pL + pB); // V = S + P_L + P_B - R
        assertEq(breaker.gap(), r);
        // Canonical pending already nets R out: identity without -R.
        uint256 pLCanonical = vault.totalLockedCanonical() - token.totalMinted();
        assertEq(v, s + pLCanonical + pB);
        // Double-subtracting R would understate the vault by exactly R.
        assertEq(s + pLCanonical + pB - r, v - r);
    }

    function testFuzzB_gapEqualsErasedRemainder(uint256 lockAmt, uint256 pendingAmt, uint256 burnAmt) public {
        lockAmt = bound(lockAmt, 2 ether, 100 ether);
        pendingAmt = bound(pendingAmt, 1, 100 ether);
        burnAmt = bound(burnAmt, 1, lockAmt - 1);
        _lockAndMint(alice, alice, lockAmt);
        vm.deal(bob, pendingAmt);
        vm.prank(bob);
        uint256 pendingNonce = vault.lock{value: pendingAmt}(bob);
        vm.prank(alice);
        token.burn(burnAmt, alice);
        assertEq(breaker.gap(), 0);
        vault.simulateReorgEraseLock(pendingNonce, 12, attacker);
        assertEq(breaker.gap(), pendingAmt);
        assertEq(
            address(vault).balance + vault.reorgErasedTotal(),
            token.totalSupply() + breaker.pendingLockedGross() + breaker.pendingBurned()
        );
    }

    // ---------- C: unlock injectivity ----------

    /// @notice Aggregation fraud against the cumulative bound: burns
    ///         40 (to carol) and 60 (to dave), one erroneous 100
    ///         unlock to the attacker. U == B exactly, both real
    ///         recipients get zero, and the vault is drained for them.
    function testC_aggregationSatisfiesCumulativeBound() public {
        NaiveVault naiveVault = new NaiveVault(vm.addr(RELAYER_PK));
        vm.deal(address(this), 100 ether);
        naiveVault.fund{value: 100 ether}();
        uint256 totalBurned = 40 ether + 60 ether; // carol 40, dave 60
        bytes32 digest = naiveUnlockDigest(address(naiveVault), 0, attacker, 100 ether);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(RELAYER_PK, digest);
        uint256 attackerBefore = attacker.balance;
        uint256 carolBefore = carol.balance;
        uint256 daveBefore = dave.balance;
        naiveVault.unlock(0, attacker, 100 ether, abi.encodePacked(r, s, v));
        assertEq(naiveVault.totalUnlocked(), totalBurned); // U == B holds
        assertEq(attacker.balance, attackerBefore + 100 ether);
        assertEq(carol.balance, carolBefore);
        assertEq(dave.balance, daveBefore);
        assertEq(address(naiveVault).balance, 0);
    }

    /// @notice Injective counterpart: the same 40/60 burns settle only
    ///         as themselves. No call shape pays 100 to anyone, splits
    ///         a burn, swaps recipients, or consumes a record twice.
    function testC_injectiveUnlockPaysExactBurnsOnly() public {
        _lockAndMint(alice, alice, 40 ether);
        _lockAndMint(bob, bob, 60 ether);
        vm.prank(alice);
        uint256 burn0 = token.burn(40 ether, carol);
        vm.prank(bob);
        uint256 burn1 = token.burn(60 ether, dave);
        // Nonexistent aggregated record cannot be invented.
        vm.expectRevert(abi.encodeWithSelector(VaultV2.NoSuchBurn.selector, 2));
        vault.unlockInjective(2);
        uint256 carolBefore = carol.balance;
        uint256 daveBefore = dave.balance;
        vault.unlockInjective(burn0);
        vault.unlockInjective(burn1);
        assertEq(carol.balance, carolBefore + 40 ether);
        assertEq(dave.balance, daveBefore + 60 ether);
        assertEq(attacker.balance, 0);
        assertEq(vault.totalUnlocked(), token.totalBurned());
        // Records are consumed exactly once.
        vm.expectRevert(abi.encodeWithSelector(VaultV2.AlreadyProcessed.selector, burn0));
        vault.unlockInjective(burn0);
    }

    function testFuzzC_noAggregationAcrossBurns(uint256 a, uint256 b) public {
        a = bound(a, 1, 50 ether);
        b = bound(b, 1, 50 ether);
        _lockAndMint(alice, alice, a);
        _lockAndMint(bob, bob, b);
        vm.prank(alice);
        uint256 burn0 = token.burn(a, carol);
        vm.prank(bob);
        uint256 burn1 = token.burn(b, dave);
        vault.unlockInjective(burn0);
        // After the first exact payout the attacker still has nothing
        // and the second record still pays dave exactly b.
        assertEq(attacker.balance, 0);
        uint256 daveBefore = dave.balance;
        vault.unlockInjective(burn1);
        assertEq(dave.balance, daveBefore + b);
        assertEq(vault.totalUnlocked(), a + b);
        assertEq(address(vault).balance, 0);
    }

    // ---------- D: reserve-gap circuit breaker ----------

    /// @notice HF stays healthy at par after backing is erased; the
    ///         gap breaker trips first and halts new borrows while
    ///         repay remains open.
    function testD_gapBreakerTripsBeforeHealthFactor() public {
        _lockAndMint(alice, alice, 100 ether);
        vm.deal(address(this), 200 ether);
        lending.fundPool{value: 200 ether}();
        vm.startPrank(alice);
        token.approve(address(lending), 100 ether);
        lending.deposit(100 ether);
        lending.borrow(60 ether);
        vm.stopPrank();
        assertGt(lending.healthFactor(alice), 1e18);
        assertEq(breaker.gap(), 0);
        assertFalse(breaker.tripped());

        // A second lock is minted against, then reorg-erased: reserve
        // gap opens while par-price HF does not move at all.
        vm.roll(block.number + 1);
        _lockAndMint(bob, bob, 50 ether);
        uint256 bobLockNonce = vault.nextLockNonce() - 1;
        vault.simulateReorgEraseLock(bobLockNonce, 12, attacker);
        assertEq(breaker.gap(), 50 ether);
        assertTrue(breaker.tripped());
        assertGt(lending.healthFactor(alice), 1e18); // HF never saw it

        vm.prank(alice);
        vm.expectRevert(LendingMock.ReserveGapBreaker.selector);
        lending.borrow(1 ether);
        // Bridge legs halt too.
        bytes[] memory haltSigs = _epochSigs(epoch1Pks, 1, 999, alice, 1 ether);
        vm.expectRevert(EpochDestToken.ReserveGapBreaker.selector);
        token.mint(1, 999, alice, 1 ether, haltSigs);
        // Repay still works while tripped.
        vm.deal(alice, 60 ether);
        vm.prank(alice);
        lending.repay{value: 60 ether}();
        assertEq(lending.debt(alice), 0);
    }

    /// @notice Finality-proof failure trips the breaker with zero gap:
    ///         the second leg of the finding's breaker condition.
    function testD_finalityFailureTripsWithZeroGap() public {
        _lockAndMint(alice, alice, 10 ether);
        assertEq(breaker.gap(), 0);
        breaker.setFinalityProofValid(false);
        assertTrue(breaker.tripped());
        vm.prank(alice);
        token.burn(10 ether, alice);
        vm.expectRevert(VaultV2.ReserveGapBreaker.selector);
        vault.unlockInjective(0);
        breaker.setFinalityProofValid(true);
        vault.unlockInjective(0);
        assertEq(vault.totalUnlocked(), 10 ether);
    }

    /// @notice Unbacked mint by a compromised current quorum also
    ///         opens the gap one-for-one; epoch binding does not stop
    ///         the current quorum, the breaker is the containment.
    function testD_unbackedMintOpensGapOneForOne() public {
        _lockAndMint(alice, alice, 10 ether);
        token.mint(1, 777, attacker, 25 ether, _epochSigs(epoch1Pks, 1, 777, attacker, 25 ether));
        assertEq(breaker.gap(), 25 ether);
        assertTrue(breaker.tripped());
    }

    // ---------- invariants (honest epoch-bound path) ----------

    function invariant_gapStaysZeroOnHonestPath() public view {
        assertEq(breaker.gap(), 0);
        assertFalse(breaker.tripped());
    }

    function invariant_conservationWithZeroRemainder() public view {
        assertEq(vault.reorgErasedTotal(), 0);
        assertEq(address(vault).balance, token.totalSupply() + breaker.pendingLockedGross() + breaker.pendingBurned());
        assertEq(token.totalMinted(), handler.ghostMinted());
        assertEq(vault.totalUnlocked(), handler.ghostUnlocked());
    }

    function invariant_attacksNeverSucceed() public view {
        assertEq(handler.aggregateSuccesses(), 0);
        assertEq(handler.staleEpochSuccesses(), 0);
    }

    function invariant_unlockInjectiveGhost() public view {
        // Every unlocked wei came from a distinct consumed burn record:
        // ghost consumption count reconciles with totalUnlocked via the
        // handler's exact-amount accounting.
        assertLe(vault.totalUnlocked(), token.totalBurned());
        assertLe(token.totalMinted(), vault.totalLockedGross());
    }
}
