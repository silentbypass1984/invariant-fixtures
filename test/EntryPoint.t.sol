// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @notice Minimal ERC-4337 EntryPoint invariant harness.
/// @dev SIMPLIFIED MODEL, not the production EntryPoint. Mechanics kept:
///      - Two-dimensional nonce: nonce = key << 64 | seq. Ops on the
///        same key must land in seq order with no gaps; different keys
///        are independent parallel lanes. The seq is consumed during
///        validation, so an op whose execution reverts still burns its
///        nonce and still pays gas; it can never be replayed.
///      - Two-phase handleOps: ALL ops are validated first (signature,
///        nonce, prefund deduction, paymaster approval), then all are
///        executed. Any validation failure reverts the WHOLE bundle:
///        no nonce consumed, no prefund kept, no execution. A paymaster
///        whose deposit covers op 1's prefund but not op 2's therefore
///        kills op 1 as well -- bundle atomicity, not partial landing.
///      - Prefund: required = (callGas + verificationGas +
///        preVerificationGas) * maxFeePerGas, deducted up front from
///        the payer's deposit (sender, or paymaster when sponsored).
///        Actual cost = (preVerificationGas + measured verification gas
///        + measured execution gas capped at callGasLimit) *
///        maxFeePerGas; the difference is refunded to the PAYER's
///        deposit (paymaster refunds go to the paymaster, never the
///        sender) and the actual cost is paid to the beneficiary.
///        Identities: deposit decrease == actual cost, beneficiary
///        gain == actual cost, refund == required - actual >= 0.
///      - Signature domain binds the full op, this EntryPoint's
///        address, and block.chainid: a signature for another
///        EntryPoint or another chain does not validate here.
///      Pinned boundaries: seq jump (gap) reverts and consumes
///      nothing, then the missing seq lands and the jumped-to seq
///      lands after it; same nonce twice in one bundle reverts the
///      bundle; seq n and n+1 same key in one bundle both land;
///      execution revert / out-of-gas / insufficient account balance
///      for value: success=false, nonce burned, gas charged;
///      verification gas over its limit fails validation (bundle
///      reverts, nothing charged); validUntil == now lands, now-1
///      fails validation; withdraw exactly the deposit works, one wei
///      more reverts; malleable twin signature validates (ecrecover)
///      but the consumed nonce makes it useless for replay.
///      V2 (review patch, V1 file untouched): four sequences
///      the V1 identities did not pin.
///      A. Authorization time: validation reads PRE-execution state
///         for the whole bundle. An op rotating the account owner
///         followed by an op signed by the OLD owner both land (the
///         old signature was valid at validation time); the same old
///         signature in the NEXT bundle fails, and a NEW-owner
///         signature inside the rotation bundle kills the bundle.
///      B. missingFunds: a self-funded op whose deposit is short
///         tops up missing = required - deposit from the account's
///         own balance during validation (production semantics).
///         The V1 identity "deposit decrease == actual cost" breaks
///         first; corrected: D1 = D0 + M - C. Sponsored ops get no
///         top-up: a short paymaster deposit still reverts.
///      C. Paymaster postOp: execute+postOp run in one inner frame;
///         a postOp revert rolls back the execution's effects and
///         flips success to false, but the nonce stays burned and
///         the paymaster still pays the actual cost. Conservation
///         survives; "execution success" does not.
///      D. Cross-lane reorder: nonce lanes are independent, business
///         semantics are not. A lane-1 op depending on lane-0 state
///         lands after it and fails before it; the failed op's seq
///         is burned, so recovery needs a re-signed seq+1 op.
///      Remaining differences from production: gas price is
///      maxFeePerGas flat (no basefee/priority split), EntryPoint
///      overhead gas is not charged to the op, postOp receives only
///      a mode flag (no context/actualGasCost, no second
///      postOpReverted call), missingFunds is paid in a separate
///      call after signature validation rather than inside
///      validateUserOp, no initCode/factory, no aggregator, no
///      stake/reputation, validationData is a bool plus a plain
///      validUntil field, and the account is a plain ECDSA owner
///      check (no session keys).

struct UserOperationV2 {
    address sender;
    uint256 nonce; // key << 64 | seq
    address target;
    uint256 value;
    bytes callData;
    uint256 callGasLimit;
    uint256 verificationGasLimit;
    uint256 preVerificationGas;
    uint256 maxFeePerGas;
    address paymaster; // address(0) = self-funded
    uint256 validUntil;
    bytes signature;
}

contract MockTargetV2 {
    uint256 public counter;
    uint256 public received;
    uint256 public flag;

    function setFlag(uint256 v) external {
        flag = v;
    }

    function bumpIfFlag() external {
        require(flag == 1, "flag not set");
        counter++;
    }

    function bump() external payable {
        counter++;
        received += msg.value;
    }

    function boom() external payable {
        revert("boom");
    }

    function burn(uint256 n) external {
        uint256 x;
        for (uint256 i = 0; i < n; i++) {
            x += i * i;
        }
        counter += x == type(uint256).max ? 1 : 1;
    }

    receive() external payable {
        received += msg.value;
    }
}

contract MockAccountV2 {
    address public owner;
    address public entryPoint;

    constructor(address owner_) {
        owner = owner_;
    }

    function setEntryPoint(address ep) external {
        require(entryPoint == address(0), "set");
        entryPoint = ep;
    }

    /// @return 0 = valid, 1 = SIG_VALIDATION_FAILED (never reverts on bad sig)
    function validateUserOp(UserOperationV2 calldata op, bytes32 userOpHash) external view returns (uint256) {
        require(msg.sender == entryPoint, "only EP");
        if (op.signature.length != 65) return 1;
        bytes32 r;
        bytes32 s;
        uint8 v;
        bytes memory sig = op.signature;
        assembly {
            r := mload(add(sig, 0x20))
            s := mload(add(sig, 0x40))
            v := byte(0, mload(add(sig, 0x60)))
        }
        bytes32 digest = keccak256(abi.encodePacked("\x19Ethereum Signed Message:\n32", userOpHash));
        address signer = ecrecover(digest, v, r, s);
        return signer == owner ? 0 : 1;
    }

    /// @notice Owner rotation, reachable only as an op whose target
    ///         is the account itself (execute() self-call).
    function rotateOwner(address newOwner) external {
        require(msg.sender == address(this), "only self");
        owner = newOwner;
    }

    /// @notice Production missingFunds: account pays the prefund
    ///         shortfall from its own balance into the EntryPoint.
    function payMissingFunds(uint256 amount) external {
        require(msg.sender == entryPoint, "only EP");
        (bool ok,) = entryPoint.call{value: amount}("");
        require(ok, "missingFunds transfer failed");
    }

    function execute(address target, uint256 value, bytes calldata data) external returns (bool ok) {
        require(msg.sender == entryPoint, "only EP");
        (ok,) = target.call{value: value}(data);
    }

    receive() external payable {}
}

contract MockPaymasterV2 {
    address public entryPoint;
    bool public sponsoring = true;
    uint256 public perOpCap = type(uint256).max;
    bool public postOpReverts;
    uint256 public postOpCalls;
    uint8 public lastPostOpMode; // 0 = opSucceeded, 1 = opReverted

    function setPostOpReverts(bool v) external {
        postOpReverts = v;
    }

    function postOp(uint8 mode) external {
        require(msg.sender == entryPoint, "only EP");
        postOpCalls++;
        lastPostOpMode = mode;
        if (postOpReverts) revert("postOp");
    }

    function setEntryPoint(address ep) external {
        require(entryPoint == address(0), "set");
        entryPoint = ep;
    }

    function setPolicy(bool sponsoring_, uint256 cap) external {
        sponsoring = sponsoring_;
        perOpCap = cap;
    }

    function validatePaymasterUserOp(UserOperationV2 calldata, uint256 requiredPrefund) external view returns (bool) {
        require(msg.sender == entryPoint, "only EP");
        return sponsoring && requiredPrefund <= perOpCap;
    }
}

contract MiniEntryPointV2 {
    error FailedOp(uint256 opIndex, string reason);

    mapping(address => uint256) public deposits;
    /// sender => key => next expected seq
    mapping(address => mapping(uint192 => uint64)) public nonceSeq;

    event UserOperationV2Event(bytes32 userOpHash, address sender, uint256 nonce, bool success, uint256 actualGasCost);

    function depositTo(address account) external payable {
        deposits[account] += msg.value;
    }

    function withdrawTo(address payable to, uint256 amount) external {
        require(deposits[msg.sender] >= amount, "insufficient deposit");
        deposits[msg.sender] -= amount;
        (bool ok,) = to.call{value: amount}("");
        require(ok, "withdraw transfer failed");
    }

    function getNonce(address sender, uint192 key) external view returns (uint256) {
        return (uint256(key) << 64) | nonceSeq[sender][key];
    }

    function requiredPrefund(UserOperationV2 calldata op) public pure returns (uint256) {
        return (op.callGasLimit + op.verificationGasLimit + op.preVerificationGas) * op.maxFeePerGas;
    }

    function getUserOpHash(UserOperationV2 calldata op) public view returns (bytes32) {
        bytes32 inner = keccak256(
            abi.encode(
                op.sender,
                op.nonce,
                op.target,
                op.value,
                keccak256(op.callData),
                op.callGasLimit,
                op.verificationGasLimit,
                op.preVerificationGas,
                op.maxFeePerGas,
                op.paymaster,
                op.validUntil
            )
        );
        return keccak256(abi.encode(inner, address(this), block.chainid));
    }

    struct Validated {
        address payer;
        uint256 required;
        uint256 verificationGasUsed;
        bytes32 userOpHash;
    }

    /// @notice Validate all, then execute all. Any validation failure
    ///         reverts the whole bundle with nothing consumed/charged.
    /// @return actualGasCosts per op; success flags via event + return.
    function handleOps(UserOperationV2[] calldata ops, address payable beneficiary)
        external
        returns (uint256[] memory actualGasCosts, bool[] memory successes)
    {
        uint256 n = ops.length;
        Validated[] memory val = new Validated[](n);
        actualGasCosts = new uint256[](n);
        successes = new bool[](n);

        // Phase 1: validation.
        for (uint256 i = 0; i < n; i++) {
            UserOperationV2 calldata op = ops[i];
            if (block.timestamp > op.validUntil) revert FailedOp(i, "expired");
            uint192 key = uint192(op.nonce >> 64);
            uint64 seq = uint64(op.nonce);
            if (seq != nonceSeq[op.sender][key]) revert FailedOp(i, "nonce");
            uint256 required = requiredPrefund(op);
            address payer = op.paymaster == address(0) ? op.sender : op.paymaster;
            uint256 missing = 0;
            if (deposits[payer] < required) {
                // Sponsored ops never top up from the sender.
                if (op.paymaster != address(0)) revert FailedOp(i, "prefund");
                missing = required - deposits[payer];
            }

            bytes32 hash = getUserOpHash(op);
            uint256 g0 = gasleft();
            uint256 sigResult = MockAccountV2(payable(op.sender)).validateUserOp(op, hash);
            if (sigResult != 0) revert FailedOp(i, "signature");
            if (op.paymaster != address(0)) {
                bool ok = MockPaymasterV2(op.paymaster).validatePaymasterUserOp(op, required);
                if (!ok) revert FailedOp(i, "paymaster");
            }
            uint256 verifUsed = g0 - gasleft();
            if (verifUsed > op.verificationGasLimit) revert FailedOp(i, "verification gas");

            if (missing > 0) {
                uint256 balBefore = address(this).balance;
                try MockAccountV2(payable(op.sender)).payMissingFunds(missing) {}
                catch {
                    revert FailedOp(i, "missingFunds");
                }
                if (address(this).balance != balBefore + missing) revert FailedOp(i, "missingFunds");
                deposits[op.sender] += missing;
            }

            nonceSeq[op.sender][key] = seq + 1;
            deposits[payer] -= required;
            val[i] = Validated(payer, required, verifUsed, hash);
        }

        // Phase 2: execution + settlement.
        uint256 beneficiaryTotal;
        for (uint256 i = 0; i < n; i++) {
            UserOperationV2 calldata op = ops[i];
            uint256 g0 = gasleft();
            bool ok;
            try this.innerHandleOp{gas: op.callGasLimit + 200_000}(op) returns (bool ok_) {
                ok = ok_;
            } catch {
                // postOp revert: execution effects rolled back with
                // the inner frame; success flips to false, nonce and
                // charge stand.
                ok = false;
            }
            // execute() itself is a thin wrapper; cap measured exec gas
            // at callGasLimit so actual <= required by construction.
            uint256 execUsed = g0 - gasleft();
            if (execUsed > op.callGasLimit) execUsed = op.callGasLimit;

            uint256 actualGas = op.preVerificationGas + val[i].verificationGasUsed + execUsed;
            uint256 actualCost = actualGas * op.maxFeePerGas;
            // actualCost <= required: verif <= limit, exec capped,
            // preVerificationGas exact.
            deposits[val[i].payer] += val[i].required - actualCost;
            beneficiaryTotal += actualCost;
            actualGasCosts[i] = actualCost;
            successes[i] = ok;
            emit UserOperationV2Event(val[i].userOpHash, op.sender, op.nonce, ok, actualCost);
        }
        if (beneficiaryTotal > 0) {
            (bool paid,) = beneficiary.call{value: beneficiaryTotal}("");
            require(paid, "beneficiary payment failed");
        }
    }

    /// @notice Execute + paymaster postOp in one frame, mirroring
    ///         production innerHandleOp: a postOp revert undoes the
    ///         execution itself.
    function innerHandleOp(UserOperationV2 calldata op) external returns (bool ok) {
        require(msg.sender == address(this), "only self");
        ok = MockAccountV2(payable(op.sender)).execute{gas: op.callGasLimit + 100_000}(op.target, op.value, op.callData);
        if (op.paymaster != address(0)) {
            MockPaymasterV2(op.paymaster).postOp(ok ? 0 : 1);
        }
    }

    receive() external payable {}
}

/// @dev Handler: valid ops (self-funded / sponsored, success / revert
///      target, keys 0..2), bad-signature ops, replay of the last op,
///      deposits, withdrawals. Ghost mirrors deposits, nonces,
///      beneficiary receipts, and successful executions.
contract EntryPointHandlerV2 is Test {
    MiniEntryPointV2 public ep;
    MockTargetV2 public target;
    MockAccountV2[2] public accounts;
    uint256[2] public pks;
    MockPaymasterV2 public paymaster;
    address payable public beneficiary;

    mapping(address => uint256) public ghostDeposit;
    mapping(address => mapping(uint192 => uint64)) public ghostSeq;
    uint256 public ghostBeneficiary;
    uint256 public ghostExecSuccess;
    uint256 public ghostTotalDeposited;
    uint256 public ghostTotalWithdrawn;
    uint256 public badSuccess; // bad-sig or replay op that landed
    uint256 public validReverted; // valid op that unexpectedly reverted

    UserOperationV2 internal lastOp;
    bool internal hasLastOp;

    constructor(
        MiniEntryPointV2 ep_,
        MockTargetV2 target_,
        MockAccountV2[2] memory accounts_,
        uint256[2] memory pks_,
        MockPaymasterV2 paymaster_,
        address payable beneficiary_
    ) {
        ep = ep_;
        target = target_;
        accounts = accounts_;
        pks = pks_;
        paymaster = paymaster_;
        beneficiary = beneficiary_;
    }

    function _sign(uint256 pk, UserOperationV2 memory op) internal view returns (bytes memory) {
        bytes32 hash = ep.getUserOpHash(op);
        bytes32 digest = keccak256(abi.encodePacked("\x19Ethereum Signed Message:\n32", hash));
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(pk, digest);
        return abi.encodePacked(r, s, v);
    }

    function _buildOp(uint256 acctIdx, uint192 key, bool sponsored, bool reverting)
        internal
        view
        returns (UserOperationV2 memory op)
    {
        op.sender = address(accounts[acctIdx]);
        op.nonce = (uint256(key) << 64) | ghostSeq[op.sender][key];
        op.target = address(target);
        op.value = 0;
        op.callData = reverting ? abi.encodeCall(MockTargetV2.boom, ()) : abi.encodeCall(MockTargetV2.bump, ());
        op.callGasLimit = 200_000;
        op.verificationGasLimit = 100_000;
        op.preVerificationGas = 21_000;
        op.maxFeePerGas = 1 gwei;
        op.paymaster = sponsored ? address(paymaster) : address(0);
        op.validUntil = block.timestamp + 1 days;
        op.signature = _sign(pks[acctIdx], op);
    }

    function handleValid(uint256 seed) external {
        uint256 acctIdx = seed % 2;
        uint192 key = uint192((seed >> 8) % 3);
        bool sponsored = (seed >> 16) % 2 == 0;
        bool reverting = (seed >> 24) % 4 == 0;
        UserOperationV2 memory op = _buildOp(acctIdx, key, sponsored, reverting);
        address payer = sponsored ? address(paymaster) : op.sender;
        // Top up payer so prefund never binds in the valid path.
        ep.depositTo{value: 1 ether}(payer);
        ghostDeposit[payer] += 1 ether;
        ghostTotalDeposited += 1 ether;

        UserOperationV2[] memory ops = new UserOperationV2[](1);
        ops[0] = op;
        try ep.handleOps(ops, beneficiary) returns (uint256[] memory costs, bool[] memory oks) {
            ghostDeposit[payer] -= costs[0];
            ghostBeneficiary += costs[0];
            ghostSeq[op.sender][key]++;
            if (oks[0]) ghostExecSuccess++;
            lastOp = op;
            hasLastOp = true;
        } catch {
            validReverted++;
        }
    }

    function handleBadSig(uint256 seed) external {
        uint256 acctIdx = seed % 2;
        uint192 key = uint192((seed >> 8) % 3);
        UserOperationV2 memory op = _buildOp(acctIdx, key, false, false);
        // Tamper after signing: value changes, signature no longer binds.
        op.value = 1 wei;
        ep.depositTo{value: 1 ether}(op.sender);
        ghostDeposit[op.sender] += 1 ether;
        ghostTotalDeposited += 1 ether;
        UserOperationV2[] memory ops = new UserOperationV2[](1);
        ops[0] = op;
        try ep.handleOps(ops, beneficiary) {
            badSuccess++;
        } catch {}
    }

    function handleReplay() external {
        if (!hasLastOp) return;
        UserOperationV2[] memory ops = new UserOperationV2[](1);
        ops[0] = lastOp;
        try ep.handleOps(ops, beneficiary) {
            badSuccess++;
        } catch {}
    }

    function deposit(uint256 seed, uint256 amount) external {
        amount = bound(amount, 1, 2 ether);
        address who = seed % 3 == 0 ? address(paymaster) : address(accounts[seed % 2]);
        ep.depositTo{value: amount}(who);
        ghostDeposit[who] += amount;
        ghostTotalDeposited += amount;
    }

    function withdraw(uint256 seed, uint256 amount) external {
        address who = seed % 3 == 0 ? address(paymaster) : address(accounts[seed % 2]);
        uint256 bal = ghostDeposit[who];
        if (bal == 0) return;
        amount = bound(amount, 1, bal);
        vm.prank(who);
        ep.withdrawTo(payable(address(this)), amount);
        ghostDeposit[who] -= amount;
        ghostTotalWithdrawn += amount;
    }

    receive() external payable {}
}

contract EntryPointInvariantV2Test is StdInvariant, Test {
    MiniEntryPointV2 internal ep;
    MockTargetV2 internal target;
    MockAccountV2 internal acctA;
    MockAccountV2 internal acctB;
    MockPaymasterV2 internal paymaster;
    address payable internal beneficiary;
    EntryPointHandlerV2 internal handler;

    uint256 internal constant PK_A = 0xA11CE;
    uint256 internal constant PK_B = 0xB0B;

    function setUp() public {
        ep = new MiniEntryPointV2();
        target = new MockTargetV2();
        acctA = new MockAccountV2(vm.addr(PK_A));
        acctB = new MockAccountV2(vm.addr(PK_B));
        acctA.setEntryPoint(address(ep));
        acctB.setEntryPoint(address(ep));
        paymaster = new MockPaymasterV2();
        paymaster.setEntryPoint(address(ep));
        beneficiary = payable(makeAddr("beneficiary"));

        MockAccountV2[2] memory accts = [acctA, acctB];
        uint256[2] memory pks = [PK_A, PK_B];
        handler = new EntryPointHandlerV2(ep, target, accts, pks, paymaster, beneficiary);
        vm.deal(address(handler), 1_000_000 ether);
        vm.deal(address(this), 1_000_000 ether);

        bytes4[] memory selectors = new bytes4[](5);
        selectors[0] = EntryPointHandlerV2.handleValid.selector;
        selectors[1] = EntryPointHandlerV2.handleBadSig.selector;
        selectors[2] = EntryPointHandlerV2.handleReplay.selector;
        selectors[3] = EntryPointHandlerV2.deposit.selector;
        selectors[4] = EntryPointHandlerV2.withdraw.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
        targetContract(address(handler));
    }

    // ---------- helpers ----------

    function _signFor(MiniEntryPointV2 ep_, uint256 pk, UserOperationV2 memory op)
        internal
        view
        returns (bytes memory)
    {
        bytes32 hash = ep_.getUserOpHash(op);
        bytes32 digest = keccak256(abi.encodePacked("\x19Ethereum Signed Message:\n32", hash));
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(pk, digest);
        return abi.encodePacked(r, s, v);
    }

    function _op(address sender, uint256 nonce) internal view returns (UserOperationV2 memory op) {
        op.sender = sender;
        op.nonce = nonce;
        op.target = address(target);
        op.value = 0;
        op.callData = abi.encodeCall(MockTargetV2.bump, ());
        op.callGasLimit = 200_000;
        op.verificationGasLimit = 100_000;
        op.preVerificationGas = 21_000;
        op.maxFeePerGas = 1 gwei;
        op.paymaster = address(0);
        op.validUntil = block.timestamp + 1 days;
    }

    function _signedOp(uint256 pk, address sender, uint256 nonce) internal view returns (UserOperationV2 memory op) {
        op = _op(sender, nonce);
        op.signature = _signFor(ep, pk, op);
    }

    function _bundle(UserOperationV2 memory op) internal pure returns (UserOperationV2[] memory ops) {
        ops = new UserOperationV2[](1);
        ops[0] = op;
    }

    function _fund(address who, uint256 amount) internal {
        ep.depositTo{value: amount}(who);
    }

    // ---------- unit / directed ----------

    function test_SelfFundedExactSettlement() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2 memory op = _signedOp(PK_A, address(acctA), 0);
        uint256 required = ep.requiredPrefund(op);
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertTrue(oks[0]);
        assertEq(target.counter(), 1);
        // Deposit decrease == actual cost; beneficiary gain == actual.
        assertEq(ep.deposits(address(acctA)), 1 ether - costs[0]);
        assertEq(beneficiary.balance, costs[0]);
        // Refund identity: actual <= required, actual >= preVerif*fee.
        assertLe(costs[0], required);
        assertGe(costs[0], op.preVerificationGas * op.maxFeePerGas);
        assertEq(ep.getNonce(address(acctA), 0), 1);
        // EP balance is exactly the remaining deposit.
        assertEq(address(ep).balance, ep.deposits(address(acctA)));
    }

    function test_SponsoredRefundGoesToPaymaster() public {
        _fund(address(paymaster), 1 ether);
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.paymaster = address(paymaster);
        op.signature = _signFor(ep, PK_A, op);
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertTrue(oks[0]);
        assertEq(ep.deposits(address(paymaster)), 1 ether - costs[0]);
        assertEq(ep.deposits(address(acctA)), 0); // sender untouched
        assertEq(beneficiary.balance, costs[0]);
    }

    function test_NonceGapRevertsThenLandsInOrder() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2 memory op1 = _signedOp(PK_A, address(acctA), 1);
        vm.expectRevert();
        ep.handleOps(_bundle(op1), beneficiary);
        // Nothing consumed or charged by the failed validation.
        assertEq(ep.getNonce(address(acctA), 0), 0);
        assertEq(ep.deposits(address(acctA)), 1 ether);
        assertEq(target.counter(), 0);
        ep.handleOps(_bundle(_signedOp(PK_A, address(acctA), 0)), beneficiary);
        ep.handleOps(_bundle(op1), beneficiary);
        assertEq(target.counter(), 2);
        assertEq(ep.getNonce(address(acctA), 0), 2);
    }

    function test_DifferentKeysParallel() public {
        _fund(address(acctA), 1 ether);
        uint256 key7Seq0 = uint256(7) << 64;
        uint256 key9Seq0 = uint256(9) << 64;
        // Key 9 lands before key 7 seq 0: independent lanes.
        ep.handleOps(_bundle(_signedOp(PK_A, address(acctA), key9Seq0)), beneficiary);
        ep.handleOps(_bundle(_signedOp(PK_A, address(acctA), key7Seq0)), beneficiary);
        assertEq(ep.getNonce(address(acctA), 7), key7Seq0 + 1);
        assertEq(ep.getNonce(address(acctA), 9), key9Seq0 + 1);
        assertEq(ep.getNonce(address(acctA), 0), 0);
    }

    function test_BundleSameKeySequentialAndDuplicateReverts() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2[] memory ops = new UserOperationV2[](2);
        ops[0] = _signedOp(PK_A, address(acctA), 0);
        ops[1] = _signedOp(PK_A, address(acctA), 1);
        (, bool[] memory oks) = ep.handleOps(ops, beneficiary);
        assertTrue(oks[0] && oks[1]);
        assertEq(target.counter(), 2);

        // Duplicate nonce inside one bundle kills the whole bundle.
        UserOperationV2[] memory dup = new UserOperationV2[](2);
        dup[0] = _signedOp(PK_A, address(acctA), 2);
        dup[1] = _signedOp(PK_A, address(acctA), 2);
        uint256 depBefore = ep.deposits(address(acctA));
        vm.expectRevert();
        ep.handleOps(dup, beneficiary);
        assertEq(target.counter(), 2);
        assertEq(ep.getNonce(address(acctA), 0), 2);
        assertEq(ep.deposits(address(acctA)), depBefore);
    }

    function test_ExecutionRevertBurnsNonceAndCharges() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.callData = abi.encodeCall(MockTargetV2.boom, ());
        op.signature = _signFor(ep, PK_A, op);
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertFalse(oks[0]);
        assertEq(target.counter(), 0);
        assertGt(costs[0], 0); // gas still charged
        assertEq(ep.deposits(address(acctA)), 1 ether - costs[0]);
        assertEq(ep.getNonce(address(acctA), 0), 1); // nonce burned
        vm.expectRevert(); // replay impossible
        ep.handleOps(_bundle(op), beneficiary);
    }

    function test_BadSignatureRevertsBundleNothingCharged() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2 memory op = _signedOp(PK_B, address(acctA), 0); // wrong key
        vm.expectRevert();
        ep.handleOps(_bundle(op), beneficiary);
        assertEq(ep.deposits(address(acctA)), 1 ether);
        assertEq(ep.getNonce(address(acctA), 0), 0);
        assertEq(beneficiary.balance, 0);
    }

    function test_CrossEntryPointAndCrossChainSignatureInvalid() public {
        _fund(address(acctA), 1 ether);
        MiniEntryPointV2 ep2 = new MiniEntryPointV2();
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.signature = _signFor(ep2, PK_A, op); // domain: other EP
        vm.expectRevert();
        ep.handleOps(_bundle(op), beneficiary);

        UserOperationV2 memory op2 = _signedOp(PK_A, address(acctA), 0);
        vm.chainId(block.chainid + 1); // domain: other chain
        vm.expectRevert();
        ep.handleOps(_bundle(op2), beneficiary);
        vm.chainId(block.chainid - 1);
        ep.handleOps(_bundle(op2), beneficiary); // valid again at home
        assertEq(target.counter(), 1);
    }

    function test_PaymasterInsufficientMidBundleKillsWholeBundle() public {
        UserOperationV2 memory op0 = _op(address(acctA), 0);
        op0.paymaster = address(paymaster);
        op0.signature = _signFor(ep, PK_A, op0);
        UserOperationV2 memory op1 = _op(address(acctB), 0);
        op1.paymaster = address(paymaster);
        op1.signature = _signFor(ep, PK_B, op1);
        uint256 required = ep.requiredPrefund(op0);
        // Exactly one prefund: op0 validates, op1 cannot be covered.
        _fund(address(paymaster), required);
        UserOperationV2[] memory ops = new UserOperationV2[](2);
        ops[0] = op0;
        ops[1] = op1;
        vm.expectRevert();
        ep.handleOps(ops, beneficiary);
        // Atomic: op0 did not execute, nonce/deposit untouched.
        assertEq(target.counter(), 0);
        assertEq(ep.getNonce(address(acctA), 0), 0);
        assertEq(ep.deposits(address(paymaster)), required);
        assertEq(beneficiary.balance, 0);
    }

    function test_PaymasterPolicyRejectAndCap() public {
        _fund(address(paymaster), 1 ether);
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.paymaster = address(paymaster);
        op.signature = _signFor(ep, PK_A, op);
        paymaster.setPolicy(false, type(uint256).max);
        vm.expectRevert();
        ep.handleOps(_bundle(op), beneficiary);
        paymaster.setPolicy(true, ep.requiredPrefund(op) - 1);
        vm.expectRevert();
        ep.handleOps(_bundle(op), beneficiary);
        paymaster.setPolicy(true, ep.requiredPrefund(op)); // cap == required passes
        ep.handleOps(_bundle(op), beneficiary);
        assertEq(target.counter(), 1);
    }

    function test_VerificationGasLimitAndExpiryBoundaries() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2 memory tight = _op(address(acctA), 0);
        tight.verificationGasLimit = 1_000; // ecrecover alone exceeds
        tight.signature = _signFor(ep, PK_A, tight);
        vm.expectRevert();
        ep.handleOps(_bundle(tight), beneficiary);
        assertEq(ep.getNonce(address(acctA), 0), 0);

        UserOperationV2 memory expired = _op(address(acctA), 0);
        expired.validUntil = block.timestamp - 1;
        expired.signature = _signFor(ep, PK_A, expired);
        vm.expectRevert();
        ep.handleOps(_bundle(expired), beneficiary);

        UserOperationV2 memory edge = _op(address(acctA), 0);
        edge.validUntil = block.timestamp; // == now lands
        edge.signature = _signFor(ep, PK_A, edge);
        ep.handleOps(_bundle(edge), beneficiary);
        assertEq(target.counter(), 1);
    }

    function test_ValueTransferAndInsufficientAccountBalance() public {
        _fund(address(acctA), 1 ether);
        vm.deal(address(acctA), 0.5 ether);
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.value = 0.5 ether;
        op.signature = _signFor(ep, PK_A, op);
        (, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertTrue(oks[0]);
        assertEq(target.received(), 0.5 ether);
        assertEq(address(acctA).balance, 0);

        UserOperationV2 memory op2 = _op(address(acctA), 1);
        op2.value = 1 wei; // account empty: execution fails, gas charged
        op2.signature = _signFor(ep, PK_A, op2);
        (uint256[] memory costs, bool[] memory oks2) = ep.handleOps(_bundle(op2), beneficiary);
        assertFalse(oks2[0]);
        assertGt(costs[0], 0);
        assertEq(ep.getNonce(address(acctA), 0), 2);
    }

    function test_WithdrawExactAndOverdraw() public {
        _fund(address(acctA), 1 ether);
        vm.prank(address(acctA));
        vm.expectRevert();
        ep.withdrawTo(beneficiary, 1 ether + 1);
        vm.prank(address(acctA));
        ep.withdrawTo(beneficiary, 1 ether);
        assertEq(ep.deposits(address(acctA)), 0);
        assertEq(beneficiary.balance, 1 ether);
        assertEq(address(ep).balance, 0);
    }

    function test_MalleableTwinValidatesButNonceBlocksReplay() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2 memory op = _op(address(acctA), 0);
        bytes32 hash = ep.getUserOpHash(op);
        bytes32 digest = keccak256(abi.encodePacked("\x19Ethereum Signed Message:\n32", hash));
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(PK_A, digest);
        uint256 n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141;
        bytes32 sTwin = bytes32(n - uint256(s));
        uint8 vTwin = v == 27 ? 28 : 27;
        op.signature = abi.encodePacked(r, sTwin, vTwin);
        ep.handleOps(_bundle(op), beneficiary); // twin accepted
        assertEq(target.counter(), 1);
        vm.expectRevert(); // same nonce: dead
        ep.handleOps(_bundle(op), beneficiary);
    }

    function test_CallGasTooSmallFailsExecutionChargedCapped() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.callData = abi.encodeCall(MockTargetV2.burn, (100_000));
        op.callGasLimit = 5_000;
        op.signature = _signFor(ep, PK_A, op);
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertFalse(oks[0]);
        assertLe(costs[0], ep.requiredPrefund(op));
        assertEq(ep.getNonce(address(acctA), 0), 1);
    }

    // ---------- fuzz ----------

    function testFuzz_SettlementIdentity(uint256 callGas, uint256 fee, bool sponsored) public {
        callGas = bound(callGas, 50_000, 500_000);
        fee = bound(fee, 1, 100 gwei);
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.callGasLimit = callGas;
        op.maxFeePerGas = fee;
        if (sponsored) op.paymaster = address(paymaster);
        op.signature = _signFor(ep, PK_A, op);
        address payer = sponsored ? address(paymaster) : address(acctA);
        uint256 required = ep.requiredPrefund(op);
        _fund(payer, required); // exactly the prefund
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertTrue(oks[0]);
        assertLe(costs[0], required);
        assertEq(ep.deposits(payer), required - costs[0]); // refund exact
        assertEq(beneficiary.balance, costs[0]);
        assertEq(address(ep).balance, required - costs[0]);
    }

    function testFuzz_NonceLanes(uint192 keyA, uint192 keyB) public {
        vm.assume(keyA != keyB);
        _fund(address(acctA), 1 ether);
        ep.handleOps(_bundle(_signedOp(PK_A, address(acctA), uint256(keyA) << 64)), beneficiary);
        ep.handleOps(_bundle(_signedOp(PK_A, address(acctA), uint256(keyB) << 64)), beneficiary);
        // Gap on keyA still reverts; seq 1 lands.
        UserOperationV2 memory gapOp = _signedOp(PK_A, address(acctA), (uint256(keyA) << 64) | 2);
        vm.expectRevert();
        ep.handleOps(_bundle(gapOp), beneficiary);
        ep.handleOps(_bundle(_signedOp(PK_A, address(acctA), (uint256(keyA) << 64) | 1)), beneficiary);
        assertEq(uint64(ep.getNonce(address(acctA), keyA)), 2);
        assertEq(uint64(ep.getNonce(address(acctA), keyB)), 1);
    }

    // ---------- V2 review patch ----------

    uint256 internal constant PK_C = 0xCAFE; // incoming owner

    function _rotateOp(uint256 nonce) internal view returns (UserOperationV2 memory op) {
        op = _op(address(acctA), nonce);
        op.target = address(acctA);
        op.callData = abi.encodeCall(MockAccountV2.rotateOwner, (vm.addr(PK_C)));
        op.signature = _signFor(ep, PK_A, op);
    }

    /// A: authorization is read at validation time, bundle-wide.
    function testV2_OwnerRotationOldSignatureLandsInSameBundle() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2[] memory ops = new UserOperationV2[](2);
        ops[0] = _rotateOp(0);
        ops[1] = _signedOp(PK_A, address(acctA), 1); // OLD owner signs
        (, bool[] memory oks) = ep.handleOps(ops, beneficiary);
        assertTrue(oks[0] && oks[1]);
        assertEq(acctA.owner(), vm.addr(PK_C));
        assertEq(target.counter(), 1); // old-signature op executed

        // Same old key in the NEXT bundle: validation now sees the
        // new owner and rejects; nothing consumed.
        UserOperationV2 memory stale = _signedOp(PK_A, address(acctA), 2);
        vm.expectRevert();
        ep.handleOps(_bundle(stale), beneficiary);
        assertEq(ep.getNonce(address(acctA), 0), 2);
        assertEq(target.counter(), 1);

        // New owner signs: lands.
        ep.handleOps(_bundle(_signedOp(PK_C, address(acctA), 2)), beneficiary);
        assertEq(target.counter(), 2);
    }

    /// A mirror: new-owner signature is TOO EARLY inside the
    /// rotation bundle and kills the whole bundle atomically.
    function testV2_NewOwnerSignatureTooEarlyKillsBundle() public {
        _fund(address(acctA), 1 ether);
        UserOperationV2[] memory ops = new UserOperationV2[](2);
        ops[0] = _rotateOp(0);
        ops[1] = _signedOp(PK_C, address(acctA), 1); // not owner YET
        vm.expectRevert();
        ep.handleOps(ops, beneficiary);
        assertEq(acctA.owner(), vm.addr(PK_A)); // rotation rolled back
        assertEq(target.counter(), 0);
        assertEq(ep.getNonce(address(acctA), 0), 0);
        assertEq(ep.deposits(address(acctA)), 1 ether);
    }

    /// B: corrected identity D1 = D0 + M - C; the V1 form
    /// (deposit decrease == actual) is false whenever M > 0.
    function testV2_MissingFundsIdentity() public {
        UserOperationV2 memory op = _signedOp(PK_A, address(acctA), 0);
        uint256 required = ep.requiredPrefund(op);
        uint256 d0 = required / 3;
        uint256 missing = required - d0;
        _fund(address(acctA), d0);
        vm.deal(address(acctA), 1 ether);
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertTrue(oks[0]);
        assertEq(ep.deposits(address(acctA)), d0 + missing - costs[0]);
        assertEq(address(acctA).balance, 1 ether - missing); // topped up
        assertEq(beneficiary.balance, costs[0]);
        assertEq(address(ep).balance, ep.deposits(address(acctA)));
        // V1 identity would predict d0 - costs[0] (underflow here):
        // the deposit GREW by missing - costs[0] instead.
        assertGt(ep.deposits(address(acctA)), d0);
    }

    function testV2_MissingFundsInsufficientAccountReverts() public {
        UserOperationV2 memory op = _signedOp(PK_A, address(acctA), 0);
        uint256 required = ep.requiredPrefund(op);
        vm.deal(address(acctA), required - 1); // deposit 0, one wei short
        vm.expectRevert();
        ep.handleOps(_bundle(op), beneficiary);
        assertEq(ep.getNonce(address(acctA), 0), 0);
        assertEq(ep.deposits(address(acctA)), 0);
        assertEq(address(acctA).balance, required - 1);
        assertEq(beneficiary.balance, 0);
        assertEq(target.counter(), 0);

        vm.deal(address(acctA), required); // exactly enough
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertTrue(oks[0]);
        assertEq(ep.deposits(address(acctA)), required - costs[0]);
        assertEq(address(acctA).balance, 0);
    }

    /// B boundary: sponsored shortfall is NOT covered by the sender.
    function testV2_SponsoredShortDepositNoMissingFunds() public {
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.paymaster = address(paymaster);
        op.signature = _signFor(ep, PK_A, op);
        _fund(address(paymaster), ep.requiredPrefund(op) - 1);
        vm.deal(address(acctA), 10 ether);
        vm.expectRevert();
        ep.handleOps(_bundle(op), beneficiary);
        assertEq(address(acctA).balance, 10 ether); // sender untouched
        assertEq(ep.getNonce(address(acctA), 0), 0);
    }

    function testFuzzV2_MissingFundsIdentity(uint256 d0, uint256 fee) public {
        fee = bound(fee, 1, 100 gwei);
        UserOperationV2 memory op = _op(address(acctA), 0);
        op.maxFeePerGas = fee;
        op.signature = _signFor(ep, PK_A, op);
        uint256 required = ep.requiredPrefund(op);
        d0 = bound(d0, 0, required);
        uint256 missing = required - d0;
        _fund(address(acctA), d0);
        vm.deal(address(acctA), missing); // exactly the shortfall
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertTrue(oks[0]);
        assertEq(ep.deposits(address(acctA)), d0 + missing - costs[0]);
        assertEq(address(acctA).balance, 0);
        assertEq(beneficiary.balance, costs[0]);
        assertEq(address(ep).balance, d0 + missing - costs[0]);
    }

    function _sponsoredOp(bytes memory callData) internal view returns (UserOperationV2 memory op) {
        op = _op(address(acctA), 0);
        op.callData = callData;
        op.paymaster = address(paymaster);
        op.signature = _signFor(ep, PK_A, op);
    }

    /// C: postOp revert undoes a successful execution; nonce burned,
    /// paymaster still pays, conservation intact.
    function testV2_PostOpRevertUndoesExecutionButCharges() public {
        _fund(address(paymaster), 1 ether);
        paymaster.setPostOpReverts(true);
        UserOperationV2 memory op = _sponsoredOp(abi.encodeCall(MockTargetV2.bump, ()));
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertFalse(oks[0]); // success flipped
        assertEq(target.counter(), 0); // execution rolled back
        assertEq(ep.getNonce(address(acctA), 0), 1); // nonce burned
        assertGt(costs[0], 0);
        assertEq(ep.deposits(address(paymaster)), 1 ether - costs[0]); // PM pays
        assertEq(ep.deposits(address(acctA)), 0);
        assertEq(beneficiary.balance, costs[0]);
        assertEq(address(ep).balance, ep.deposits(address(paymaster)));
        vm.expectRevert(); // replay dead
        ep.handleOps(_bundle(op), beneficiary);
    }

    function testV2_PostOpOkPreservesSuccessAndMode() public {
        _fund(address(paymaster), 1 ether);
        UserOperationV2 memory op = _sponsoredOp(abi.encodeCall(MockTargetV2.bump, ()));
        (, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertTrue(oks[0]);
        assertEq(target.counter(), 1);
        assertEq(paymaster.postOpCalls(), 1);
        assertEq(paymaster.lastPostOpMode(), 0); // opSucceeded
    }

    function testV2_PostOpModeOnExecutionRevert() public {
        _fund(address(paymaster), 1 ether);
        UserOperationV2 memory op = _sponsoredOp(abi.encodeCall(MockTargetV2.boom, ()));
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertFalse(oks[0]);
        assertEq(paymaster.lastPostOpMode(), 1); // opReverted
        assertEq(ep.deposits(address(paymaster)), 1 ether - costs[0]);
        assertEq(ep.getNonce(address(acctA), 0), 1);
    }

    /// C compound: execution reverts AND postOp reverts -- still
    /// charged, still burned, no double-flip back to success.
    function testV2_PostOpRevertAfterExecutionRevertStillCharged() public {
        _fund(address(paymaster), 1 ether);
        paymaster.setPostOpReverts(true);
        UserOperationV2 memory op = _sponsoredOp(abi.encodeCall(MockTargetV2.boom, ()));
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(_bundle(op), beneficiary);
        assertFalse(oks[0]);
        assertEq(target.counter(), 0);
        assertEq(ep.getNonce(address(acctA), 0), 1);
        assertEq(ep.deposits(address(paymaster)), 1 ether - costs[0]);
        assertEq(beneficiary.balance, costs[0]);
    }

    function _laneOps() internal view returns (UserOperationV2 memory setOp, UserOperationV2 memory depOp) {
        setOp = _op(address(acctA), 0); // key 0, seq 0: set flag
        setOp.callData = abi.encodeCall(MockTargetV2.setFlag, (1));
        setOp.signature = _signFor(ep, PK_A, setOp);
        depOp = _op(address(acctA), uint256(1) << 64); // key 1, seq 0
        depOp.callData = abi.encodeCall(MockTargetV2.bumpIfFlag, ());
        depOp.signature = _signFor(ep, PK_A, depOp);
    }

    /// D: dependency order lands both.
    function testV2_CrossLaneDependencyOrderLands() public {
        _fund(address(acctA), 1 ether);
        (UserOperationV2 memory setOp, UserOperationV2 memory depOp) = _laneOps();
        UserOperationV2[] memory ops = new UserOperationV2[](2);
        ops[0] = setOp;
        ops[1] = depOp;
        (, bool[] memory oks) = ep.handleOps(ops, beneficiary);
        assertTrue(oks[0] && oks[1]);
        assertEq(target.counter(), 1);
    }

    /// D: bundler reorder flips semantics; failed lane-1 seq is
    /// burned, recovery requires re-signing seq+1.
    function testV2_CrossLaneReorderFlipsAndBurnsSeq() public {
        _fund(address(acctA), 1 ether);
        (UserOperationV2 memory setOp, UserOperationV2 memory depOp) = _laneOps();
        UserOperationV2[] memory ops = new UserOperationV2[](2);
        ops[0] = depOp; // dependency not yet set
        ops[1] = setOp;
        (uint256[] memory costs, bool[] memory oks) = ep.handleOps(ops, beneficiary);
        assertFalse(oks[0]); // flipped by reorder alone
        assertTrue(oks[1]);
        assertEq(target.flag(), 1);
        assertEq(target.counter(), 0);
        assertGt(costs[0], 0); // failed op still charged
        assertEq(ep.deposits(address(acctA)), 1 ether - costs[0] - costs[1]);
        assertEq(ep.getNonce(address(acctA), 1), (uint256(1) << 64) | 1);
        assertEq(ep.getNonce(address(acctA), 0), 1);

        vm.expectRevert(); // same signed op is dead: seq burned
        ep.handleOps(_bundle(depOp), beneficiary);

        // Re-signed at seq 1, flag now set: lands.
        UserOperationV2 memory retry = _op(address(acctA), (uint256(1) << 64) | 1);
        retry.callData = abi.encodeCall(MockTargetV2.bumpIfFlag, ());
        retry.signature = _signFor(ep, PK_A, retry);
        (, bool[] memory oks2) = ep.handleOps(_bundle(retry), beneficiary);
        assertTrue(oks2[0]);
        assertEq(target.counter(), 1);
    }

    // ---------- invariants ----------

    function invariant_DepositsMatchGhostAndBalance() public view {
        uint256 sum = ep.deposits(address(acctA)) + ep.deposits(address(acctB)) + ep.deposits(address(paymaster));
        assertEq(address(ep).balance, sum);
        assertEq(ep.deposits(address(acctA)), handler.ghostDeposit(address(acctA)));
        assertEq(ep.deposits(address(acctB)), handler.ghostDeposit(address(acctB)));
        assertEq(ep.deposits(address(paymaster)), handler.ghostDeposit(address(paymaster)));
    }

    function invariant_Conservation() public view {
        assertEq(
            handler.ghostTotalDeposited(),
            address(ep).balance + handler.ghostBeneficiary() + handler.ghostTotalWithdrawn()
        );
        assertEq(beneficiary.balance, handler.ghostBeneficiary());
    }

    function invariant_NoncesMatchGhost() public view {
        for (uint192 k = 0; k < 3; k++) {
            assertEq(ep.nonceSeq(address(acctA), k), handler.ghostSeq(address(acctA), k));
            assertEq(ep.nonceSeq(address(acctB), k), handler.ghostSeq(address(acctB), k));
        }
    }

    function invariant_NoBadLandingExecutionsMatch() public view {
        assertEq(handler.badSuccess(), 0);
        assertEq(handler.validReverted(), 0);
        assertEq(target.counter(), handler.ghostExecSuccess());
    }
}
