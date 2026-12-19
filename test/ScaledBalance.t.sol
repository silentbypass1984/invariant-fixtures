// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// Scaled balance V2: answers the four review findings on V1.
//   A. Rounding direction. V1 used half-up everywhere (legacy Aave
//      WadRayMath): same-direction rounding errors accumulate, the
//      scaled>0 guard is not sufficient, and no fixed wei slack is
//      an inductive invariant. V2 adds a Fixed mode (Aave V3.5+
//      direction): supply mints scaled DOWN, withdraw burns scaled
//      UP, withdraw-all pays DOWN, balanceOf reads DOWN; debt side
//      mirrors (borrow mints scaled UP, repay burns DOWN, repay-all
//      pays UP, debtBalanceOf reads UP). Every rounding then favors
//      the pool, so a dust supply/withdraw-all cycle can never
//      profit and pool surplus is non-decreasing across cycles.
//      Legacy mode is kept in the same contract for direct contrast.
//   B. Compounding. V1 accrued the borrow index LINEARLY per
//      interval, understating Aave's compounded debt. The gap for
//      principal D0 and x = rate*dt/year is D0*(e^x - 1 - x) at
//      full compounding; Aave's third-order binomial factor sits
//      between linear and e^x. Pinned numerically with a series
//      upper bound for e^x, not by assertion of the closed form.
//   C. Deficit accounting. Bad debt is written off into a deficit
//      ledger WITHOUT lowering the supply index (no socialization,
//      index monotonicity survives). Book identity
//      cash + debt + deficit - claims == surplus is preserved by
//      write-off; economic solvency claims <= cash + debt is what
//      breaks. The 10% reserve factor is an interest split, not
//      principal insurance: a principal-sized write-off dwarfs the
//      accumulated reserve surplus.
//   D. Transfer + segmented interest. Interest belongs to whoever
//      held scaled balance during each index segment:
//      interest = sum over segments of s_k * (p_{k+1} - p_k).
//      The static formula (final scaled x total index delta) breaks
//      after a mid-period transfer; the segmented sum matches claim
//      growth. transferUnderlying burns scaled UP (V3.7 direction),
//      total scaled is conserved exactly by transfer.
// @dev Mock boundaries unchanged from V1: uncollateralized borrow
//      accounting, single asset, utilization sampled at interval
//      start, linear index accrual inside the pool (compounding is
//      priced in section B, not adopted), write-off is an owner
//      action standing in for liquidation shortfall recognition.

contract MockERC20V2 {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        require(balanceOf[msg.sender] >= amount, "bal");
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        require(allowance[from][msg.sender] >= amount, "allow");
        require(balanceOf[from] >= amount, "bal");
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

contract ScaledPoolV2 {
    uint256 public constant RAY = 1e27;
    uint256 public constant SECONDS_PER_YEAR = 365 days;
    uint256 public constant RESERVE_FACTOR = 0.1e27;

    MockERC20V2 public immutable token;
    address public immutable owner;
    bool public immutable fixedRounding; // false = legacy half-up

    uint256 public borrowRate;
    uint256 public liquidityIndex = RAY;
    uint256 public borrowIndex = RAY;
    uint256 public lastUpdate;
    uint256 public deficit; // written-off debt value, underlying units

    mapping(address => uint256) public scaledSupplyOf;
    mapping(address => uint256) public scaledDebtOf;
    uint256 public totalScaledSupply;
    uint256 public totalScaledDebt;

    constructor(MockERC20V2 token_, uint256 borrowRate_, bool fixedRounding_) {
        token = token_;
        owner = msg.sender;
        borrowRate = borrowRate_;
        fixedRounding = fixedRounding_;
        lastUpdate = block.timestamp;
    }

    // ---- ray math, three directions ----
    function rayMulHalfUp(uint256 a, uint256 b) public pure returns (uint256) {
        return (a * b + RAY / 2) / RAY;
    }

    function rayDivHalfUp(uint256 a, uint256 b) public pure returns (uint256) {
        return (a * RAY + b / 2) / b;
    }

    function rayMulFloor(uint256 a, uint256 b) public pure returns (uint256) {
        return (a * b) / RAY;
    }

    function rayMulCeil(uint256 a, uint256 b) public pure returns (uint256) {
        uint256 prod = a * b;
        return prod == 0 ? 0 : (prod - 1) / RAY + 1;
    }

    function rayDivFloor(uint256 a, uint256 b) public pure returns (uint256) {
        return (a * RAY) / b;
    }

    function rayDivCeil(uint256 a, uint256 b) public pure returns (uint256) {
        uint256 num = a * RAY;
        return num == 0 ? 0 : (num - 1) / b + 1;
    }

    // claim reads DOWN in fixed mode, debt reads UP
    function _claimMul(uint256 scaled, uint256 index) internal view returns (uint256) {
        return fixedRounding ? rayMulFloor(scaled, index) : rayMulHalfUp(scaled, index);
    }

    function _debtMul(uint256 scaled, uint256 index) internal view returns (uint256) {
        return fixedRounding ? rayMulCeil(scaled, index) : rayMulHalfUp(scaled, index);
    }

    // ---- index projection / accrual (linear per interval, as V1) ----
    function _projected() internal view returns (uint256 liqIdx, uint256 borIdx) {
        liqIdx = liquidityIndex;
        borIdx = borrowIndex;
        uint256 dt = block.timestamp - lastUpdate;
        if (dt == 0) return (liqIdx, borIdx);
        if (totalScaledDebt > 0) {
            borIdx = rayMulFloor(borrowIndex, RAY + (borrowRate * dt) / SECONDS_PER_YEAR);
            uint256 debtValue = _debtMul(totalScaledDebt, borrowIndex);
            uint256 claimsValue = _claimMul(totalScaledSupply, liquidityIndex);
            uint256 utilization = claimsValue == 0 ? RAY : rayDivFloor(debtValue, claimsValue);
            if (utilization > RAY) utilization = RAY;
            uint256 liqRate = rayMulFloor(rayMulFloor(borrowRate, utilization), RAY - RESERVE_FACTOR);
            liqIdx = rayMulFloor(liquidityIndex, RAY + (liqRate * dt) / SECONDS_PER_YEAR);
        }
    }

    function getLiquidityIndex() public view returns (uint256) {
        (uint256 liqIdx,) = _projected();
        return liqIdx;
    }

    function getBorrowIndex() public view returns (uint256) {
        (, uint256 borIdx) = _projected();
        return borIdx;
    }

    function accrue() public {
        (liquidityIndex, borrowIndex) = _projected();
        lastUpdate = block.timestamp;
    }

    function balanceOf(address user) public view returns (uint256) {
        return _claimMul(scaledSupplyOf[user], getLiquidityIndex());
    }

    function debtBalanceOf(address user) public view returns (uint256) {
        return _debtMul(scaledDebtOf[user], getBorrowIndex());
    }

    function totalClaims() public view returns (uint256) {
        return _claimMul(totalScaledSupply, getLiquidityIndex());
    }

    function totalDebt() public view returns (uint256) {
        return _debtMul(totalScaledDebt, getBorrowIndex());
    }

    /// cash + debt + deficit - claims; preserved by write-off (C).
    function bookSurplus() public view returns (int256) {
        return int256(token.balanceOf(address(this))) + int256(totalDebt()) + int256(deficit)
            - int256(totalClaims());
    }

    // ---- actions ----
    function supply(uint256 amount) external returns (uint256 scaled) {
        accrue();
        scaled = fixedRounding ? rayDivFloor(amount, liquidityIndex) : rayDivHalfUp(amount, liquidityIndex);
        require(scaled > 0, "dust supply");
        require(token.transferFrom(msg.sender, address(this), amount), "tf");
        scaledSupplyOf[msg.sender] += scaled;
        totalScaledSupply += scaled;
    }

    function withdraw(uint256 amount) external returns (uint256 paid) {
        accrue();
        uint256 scaledBurn;
        if (amount == type(uint256).max) {
            scaledBurn = scaledSupplyOf[msg.sender];
            paid = _claimMul(scaledBurn, liquidityIndex); // all: DOWN
        } else {
            paid = amount;
            scaledBurn =
                fixedRounding ? rayDivCeil(amount, liquidityIndex) : rayDivHalfUp(amount, liquidityIndex);
            require(amount == 0 || scaledBurn > 0, "dust withdraw");
        }
        require(scaledBurn <= scaledSupplyOf[msg.sender], "scaled");
        require(paid <= token.balanceOf(address(this)), "illiquid");
        scaledSupplyOf[msg.sender] -= scaledBurn;
        totalScaledSupply -= scaledBurn;
        require(token.transfer(msg.sender, paid), "tf");
    }

    function borrow(uint256 amount) external returns (uint256 scaled) {
        accrue();
        scaled = fixedRounding ? rayDivCeil(amount, borrowIndex) : rayDivHalfUp(amount, borrowIndex);
        require(scaled > 0, "dust borrow");
        require(amount <= token.balanceOf(address(this)), "illiquid");
        scaledDebtOf[msg.sender] += scaled;
        totalScaledDebt += scaled;
        require(token.transfer(msg.sender, amount), "tf");
    }

    function repay(uint256 amount) external returns (uint256 paid) {
        accrue();
        uint256 scaledBurn;
        if (amount == type(uint256).max) {
            scaledBurn = scaledDebtOf[msg.sender];
            paid = _debtMul(scaledBurn, borrowIndex); // all: UP
        } else {
            paid = amount;
            scaledBurn = fixedRounding ? rayDivFloor(amount, borrowIndex) : rayDivHalfUp(amount, borrowIndex);
            require(amount == 0 || scaledBurn > 0, "dust repay");
        }
        require(scaledBurn <= scaledDebtOf[msg.sender], "scaled debt");
        require(token.transferFrom(msg.sender, address(this), paid), "tf");
        scaledDebtOf[msg.sender] -= scaledBurn;
        totalScaledDebt -= scaledBurn;
    }

    /// Move exact scaled balance; total scaled conserved (D).
    function transferScaled(address to, uint256 scaled) external {
        accrue();
        require(scaled <= scaledSupplyOf[msg.sender], "scaled");
        scaledSupplyOf[msg.sender] -= scaled;
        scaledSupplyOf[to] += scaled;
    }

    /// Move an underlying-denominated amount; scaled burned UP in
    /// fixed mode (V3.7 direction), receiver claim >= amount.
    function transferUnderlying(address to, uint256 amount) external returns (uint256 scaledMoved) {
        accrue();
        scaledMoved =
            fixedRounding ? rayDivCeil(amount, liquidityIndex) : rayDivHalfUp(amount, liquidityIndex);
        require(scaledMoved <= scaledSupplyOf[msg.sender], "scaled");
        scaledSupplyOf[msg.sender] -= scaledMoved;
        scaledSupplyOf[to] += scaledMoved;
    }

    /// Recognize bad debt: burn scaled debt into the deficit ledger.
    /// Supply index is NOT lowered (no socialization).
    function writeOff(address user, uint256 scaledAmount) external returns (uint256 value) {
        require(msg.sender == owner, "owner");
        accrue();
        require(scaledAmount <= scaledDebtOf[user], "scaled debt");
        value = _debtMul(scaledAmount, borrowIndex);
        scaledDebtOf[user] -= scaledAmount;
        totalScaledDebt -= scaledAmount;
        deficit += value;
    }

    function setBorrowRate(uint256 newRate) external {
        require(msg.sender == owner, "owner");
        accrue();
        borrowRate = newRate;
    }
}

contract ScaledHandlerV2 is Test {
    MockERC20V2 public token;
    ScaledPoolV2 public pool;
    address[] public actors;
    uint256 public lastLiqIndex;
    uint256 public lastBorIndex;
    uint256 public monoViolations;

    constructor() {
        token = new MockERC20V2();
        pool = new ScaledPoolV2(token, 0.1e27, true); // fixed rounding
        for (uint256 i = 0; i < 3; i++) {
            address a = address(uint160(0xB000 + i));
            actors.push(a);
            token.mint(a, 1e30);
            vm.prank(a);
            token.approve(address(pool), type(uint256).max);
        }
        lastLiqIndex = pool.getLiquidityIndex();
        lastBorIndex = pool.getBorrowIndex();
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % actors.length];
    }

    function _checkMono() internal {
        uint256 liq = pool.getLiquidityIndex();
        uint256 bor = pool.getBorrowIndex();
        if (liq < lastLiqIndex || bor < lastBorIndex) monoViolations++;
        lastLiqIndex = liq;
        lastBorIndex = bor;
    }

    function supply(uint256 seed, uint256 amount) external {
        amount = bound(amount, 1, 1e24); // dust included: A is the point
        vm.prank(_actor(seed));
        try pool.supply(amount) {} catch {}
        _checkMono();
    }

    function withdraw(uint256 seed, uint256 amount) external {
        address a = _actor(seed);
        uint256 cap = pool.balanceOf(a);
        uint256 liquid = token.balanceOf(address(pool));
        if (cap > liquid) cap = liquid;
        if (cap == 0) return;
        amount = bound(amount, 1, cap);
        vm.prank(a);
        try pool.withdraw(amount) {} catch {}
        _checkMono();
    }

    function withdrawAll(uint256 seed) external {
        vm.prank(_actor(seed));
        try pool.withdraw(type(uint256).max) {} catch {}
        _checkMono();
    }

    function borrow(uint256 seed, uint256 amount) external {
        uint256 liquid = token.balanceOf(address(pool));
        if (liquid == 0) return;
        amount = bound(amount, 1, liquid > 1e24 ? 1e24 : liquid);
        vm.prank(_actor(seed));
        try pool.borrow(amount) {} catch {}
        _checkMono();
    }

    function repay(uint256 seed, uint256 amount) external {
        address a = _actor(seed);
        uint256 debt = pool.debtBalanceOf(a);
        if (debt == 0) return;
        amount = bound(amount, 1, debt);
        vm.prank(a);
        try pool.repay(amount) {} catch {}
        _checkMono();
    }

    function transferScaled(uint256 seed, uint256 scaled) external {
        address from = _actor(seed);
        uint256 bal = pool.scaledSupplyOf(from);
        if (bal == 0) return;
        scaled = bound(scaled, 1, bal);
        vm.prank(from);
        pool.transferScaled(_actor(seed + 1), scaled);
        _checkMono();
    }

    function warp(uint256 dt) external {
        vm.warp(block.timestamp + bound(dt, 0, 30 days));
        _checkMono();
    }

    function setRate(uint256 rate) external {
        pool.setBorrowRate(bound(rate, 0, 0.5e27));
        _checkMono();
    }
}

contract ScaledBalanceInvariantV2Test is StdInvariant, Test {
    uint256 internal constant RAY = 1e27;
    ScaledHandlerV2 handler;
    ScaledPoolV2 pool;
    MockERC20V2 token;
    address alice = address(0xA11CE);
    address bob = address(0xB0B);
    address carol = address(0xCA401);

    function setUp() public {
        handler = new ScaledHandlerV2();
        pool = handler.pool();
        token = handler.token();
        bytes4[] memory selectors = new bytes4[](8);
        selectors[0] = ScaledHandlerV2.supply.selector;
        selectors[1] = ScaledHandlerV2.withdraw.selector;
        selectors[2] = ScaledHandlerV2.withdrawAll.selector;
        selectors[3] = ScaledHandlerV2.borrow.selector;
        selectors[4] = ScaledHandlerV2.repay.selector;
        selectors[5] = ScaledHandlerV2.transferScaled.selector;
        selectors[6] = ScaledHandlerV2.warp.selector;
        selectors[7] = ScaledHandlerV2.setRate.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
        targetContract(address(handler));
    }

    // ---- invariants (fixed rounding: zero slack, dust included) ----

    function invariant_solvencyZeroSlack() public view {
        // claims read DOWN, debt reads UP, every action rounds for
        // the pool: no wei slack needed, unlike V1's +16.
        assertLe(pool.totalClaims(), token.balanceOf(address(pool)) + pool.totalDebt());
        assertGe(pool.bookSurplus(), 0);
    }

    function invariant_scaledConservation() public view {
        uint256 sSum;
        uint256 dSum;
        for (uint256 i = 0; i < 3; i++) {
            address a = handler.actors(i);
            sSum += pool.scaledSupplyOf(a);
            dSum += pool.scaledDebtOf(a);
        }
        assertEq(sSum, pool.totalScaledSupply());
        assertEq(dSum, pool.totalScaledDebt());
    }

    function invariant_indexMonotonic() public view {
        assertEq(handler.monoViolations(), 0);
        assertGe(pool.getLiquidityIndex(), RAY);
        assertGe(pool.getBorrowIndex(), RAY);
    }

    function invariant_tokenConservation() public view {
        uint256 sum = token.balanceOf(address(pool));
        for (uint256 i = 0; i < 3; i++) {
            sum += token.balanceOf(handler.actors(i));
        }
        assertEq(sum, token.totalSupply());
    }

    // ---- helpers ----

    function _makePool(bool fixedRounding, uint256 rate)
        internal
        returns (MockERC20V2 t, ScaledPoolV2 p)
    {
        t = new MockERC20V2();
        p = new ScaledPoolV2(t, rate, fixedRounding);
        address[3] memory users = [alice, bob, carol];
        for (uint256 i = 0; i < 3; i++) {
            t.mint(users[i], 1e30);
            vm.prank(users[i]);
            t.approve(address(p), type(uint256).max);
        }
    }

    /// Same grown state as V1: supply 1000e18, borrow 900e18 at
    /// 100%/yr, warp 2y -> liqIndex 2.62 RAY, borIndex 3 RAY.
    function _grownPool(bool fixedRounding) internal returns (MockERC20V2 t, ScaledPoolV2 p) {
        (t, p) = _makePool(fixedRounding, 1e27);
        vm.prank(alice);
        p.supply(1000e18);
        vm.prank(bob);
        p.borrow(900e18);
        vm.warp(block.timestamp + 2 * 365 days);
    }

    // ---- A. rounding direction ----

    function testA_dustCycleLegacyProfitsFixedNever() public {
        // legacy half-up at 2.62 RAY: supply 2 -> scaled 1 -> pays 3
        (MockERC20V2 tL, ScaledPoolV2 legacy) = _grownPool(false);
        uint256 beforeL = tL.balanceOf(carol);
        int256 surplusL = legacy.bookSurplus();
        for (uint256 i = 0; i < 10; i++) {
            vm.prank(carol);
            legacy.supply(2);
            vm.prank(carol);
            assertEq(legacy.withdraw(type(uint256).max), 3);
        }
        assertEq(tL.balanceOf(carol), beforeL + 10); // extracted
        assertLt(legacy.bookSurplus(), surplusL); // surplus drained

        // fixed: supply 3 -> scaled 1 (floor), withdraw-all pays 2
        // (floor 2.62); supply 2 mints scaled 0 and reverts.
        (MockERC20V2 tF, ScaledPoolV2 fixedP) = _grownPool(true);
        vm.prank(carol);
        vm.expectRevert(bytes("dust supply"));
        fixedP.supply(2);
        uint256 beforeF = tF.balanceOf(carol);
        int256 surplusF = fixedP.bookSurplus();
        for (uint256 i = 0; i < 10; i++) {
            vm.prank(carol);
            assertEq(fixedP.supply(3), 1);
            vm.prank(carol);
            assertEq(fixedP.withdraw(type(uint256).max), 2);
            assertGe(fixedP.bookSurplus(), surplusF); // never decreases
            surplusF = fixedP.bookSurplus();
        }
        assertEq(tF.balanceOf(carol), beforeF - 10); // cycler pays dust
    }

    function testA_withdrawBurnsUpFixedHalfUpLegacy() public {
        // withdraw 3 wei at 2.62 RAY: fixed burns ceil(3/2.62)=2
        // scaled, legacy burns half-up(3/2.62)=1 scaled.
        (, ScaledPoolV2 fixedP) = _grownPool(true);
        uint256 sBefore = fixedP.scaledSupplyOf(alice);
        vm.prank(alice);
        fixedP.withdraw(3);
        assertEq(sBefore - fixedP.scaledSupplyOf(alice), 2);

        (, ScaledPoolV2 legacy) = _grownPool(false);
        uint256 sBeforeL = legacy.scaledSupplyOf(alice);
        vm.prank(alice);
        legacy.withdraw(3);
        assertEq(sBeforeL - legacy.scaledSupplyOf(alice), 1);
    }

    function testFuzzA_fixedRoundtripNeverProfits(uint256 amount, uint256 index) public {
        amount = bound(amount, 1, 1e24);
        index = bound(index, RAY, 100 * RAY);
        (, ScaledPoolV2 p) = _makePool(true, 0);
        uint256 scaled = p.rayDivFloor(amount, index);
        uint256 payout = p.rayMulFloor(scaled, index);
        assertLe(payout, amount); // exact, no bound slack
        // withdraw-amount then claim remainder: burn-up means the
        // remaining claim drops by at least the amount paid
        uint256 claimBefore = p.rayMulFloor(1e24, index);
        uint256 burn = p.rayDivCeil(amount, index);
        if (burn <= 1e24) {
            uint256 claimAfter = p.rayMulFloor(1e24 - burn, index);
            assertLe(claimAfter + amount, claimBefore + 1);
        }
    }

    function testFuzzA_legacyRoundtripCanProfit(uint256 amount, uint256 index) public {
        amount = bound(amount, 1, 1e6);
        index = bound(index, RAY, 100 * RAY);
        (, ScaledPoolV2 p) = _makePool(false, 0);
        uint256 scaled = p.rayDivHalfUp(amount, index);
        uint256 payout = p.rayMulHalfUp(scaled, index);
        // half-up only bounds the error, sign is free (V1 finding)
        uint256 diff = payout >= amount ? payout - amount : amount - payout;
        assertLe(diff, index / RAY + 1);
    }

    // ---- B. compounding error bound ----

    /// e^x upper bound in ray via series to x^6 plus geometric tail,
    /// valid for x <= 1 RAY. All terms floored except the tail,
    /// which is ceiled, so the sum stays an upper bound up to the
    /// per-term floor dust asserted separately.
    function _expUpperRay(uint256 x) internal pure returns (uint256) {
        uint256 term = RAY;
        uint256 sum = RAY;
        for (uint256 k = 1; k <= 6; k++) {
            term = (term * x) / RAY / k;
            sum += term;
        }
        // tail <= term7 / (1 - x/8); term7 computed with ceil steps
        uint256 t7 = term;
        t7 = (t7 * x + RAY - 1) / RAY;
        t7 = (t7 + 6) / 7;
        uint256 tail = (t7 * 8 * RAY) / (8 * RAY - x) + 8;
        return sum + tail + 8; // +8 wei covers per-term floor dust
    }

    function testB_linearUnderstatesCompounded() public {
        // D0 = 900e18, rate 100%/yr, 2y: x = 2.
        // linear factor 3, e^2 = 7.389: linear debt 2700e18 vs
        // compounded ~6650e18. The V1 fixture understates by >2x.
        (, ScaledPoolV2 p) = _grownPool(true);
        assertEq(p.totalDebt(), 2700e18);
        uint256 x = 2 * RAY;
        // e^2 via (e^1)^2 with the series bound at x=1
        uint256 e1 = _expUpperRay(RAY);
        uint256 e2Upper = (e1 * e1) / RAY;
        assertGt(e2Upper, 7.38e27);
        assertLt(e2Upper, 7.40e27);
        uint256 compoundedUpper = (900e18 * e2Upper) / RAY;
        assertGt(compoundedUpper, 2 * p.totalDebt());
        // error bound D0*(e^x - 1 - x) covers the gap
        uint256 gapBound = (900e18 * (e2Upper - RAY - x)) / RAY;
        assertLe(compoundedUpper - p.totalDebt(), gapBound);
    }

    function testFuzzB_cubicBetweenLinearAndExp(uint256 rate, uint256 dt, uint256 principal)
        public
    {
        rate = bound(rate, 0, RAY); // <=100%/yr
        dt = bound(dt, 0, 365 days);
        principal = bound(principal, 1e18, 1e24);
        uint256 x = (rate * dt) / 365 days; // <= 1 RAY
        uint256 linear = RAY + x;
        uint256 x2 = (x * x) / RAY;
        uint256 x3 = (x2 * x) / RAY;
        uint256 cubic = RAY + x + x2 / 2 + x3 / 6; // Aave binomial
        uint256 expUpper = _expUpperRay(x);
        assertLe(linear, cubic);
        assertLe(cubic, expUpper);
        // debt error of linear vs compounded <= D0*(e^x - 1 - x)
        uint256 linearDebt = (principal * linear) / RAY;
        uint256 cubicDebt = (principal * cubic) / RAY;
        uint256 gapBound = (principal * (expUpper - RAY - x)) / RAY + 2;
        assertLe(cubicDebt - linearDebt, gapBound);
        // and the gap is real once x is non-trivial
        if (x >= 0.5e27) assertGt(cubicDebt, linearDebt);
    }

    // ---- C. deficit accounting ----

    function testC_writeOffIdentityAndIndexUnchanged() public {
        (MockERC20V2 t, ScaledPoolV2 p) = _grownPool(true);
        // claims 2620e18, debt 2700e18, cash 100e18, surplus 180e18
        assertEq(p.bookSurplus(), 180e18);
        uint256 liqBefore = p.getLiquidityIndex();
        // bob defaults on everything: write off all scaled debt
        uint256 value = p.writeOff(bob, p.scaledDebtOf(bob));
        assertEq(value, 2700e18);
        assertEq(p.deficit(), 2700e18);
        assertEq(p.totalDebt(), 0);
        // index NOT lowered: no socialization, monotonicity intact
        assertEq(p.getLiquidityIndex(), liqBefore);
        assertEq(p.totalClaims(), 2620e18);
        // book identity preserved exactly
        assertEq(p.bookSurplus(), 180e18);
        assertEq(
            t.balanceOf(address(p)) + p.totalDebt() + p.deficit(),
            p.totalClaims() + 180e18
        );
        // economic solvency is what broke: claims >> cash + debt
        assertGt(p.totalClaims(), t.balanceOf(address(p)) + p.totalDebt());
        // reserve surplus (180e18, the 10% interest split) covers
        // only a fraction of principal-sized deficit (2700e18)
        assertLt(uint256(p.bookSurplus()), p.deficit() / 10);
    }

    function testC_partialWriteOffThenRepayRest() public {
        (, ScaledPoolV2 p) = _grownPool(true);
        int256 surplusBefore = p.bookSurplus();
        uint256 half = p.scaledDebtOf(bob) / 2;
        p.writeOff(bob, half);
        assertEq(p.bookSurplus(), surplusBefore);
        // remaining debt still repayable; deficit stays on the books
        vm.prank(bob);
        p.repay(type(uint256).max);
        assertEq(p.totalScaledDebt(), 0);
        assertGt(p.deficit(), 0);
        // alice can now withdraw only cash on hand, claim unchanged
        vm.prank(alice);
        vm.expectRevert(bytes("illiquid"));
        p.withdraw(type(uint256).max);
        assertEq(p.balanceOf(alice), 2620e18);
    }

    function testFuzzC_writeOffPreservesIdentity(uint256 frac) public {
        frac = bound(frac, 0, 1e18);
        (, ScaledPoolV2 p) = _grownPool(true);
        int256 surplusBefore = p.bookSurplus();
        uint256 liqBefore = p.getLiquidityIndex();
        uint256 scaled = (p.scaledDebtOf(bob) * frac) / 1e18;
        p.writeOff(bob, scaled);
        // identity holds up to ceil/floor dust on the written value
        int256 surplusAfter = p.bookSurplus();
        int256 drift = surplusAfter >= surplusBefore
            ? surplusAfter - surplusBefore
            : surplusBefore - surplusAfter;
        assertLe(drift, 2);
        assertEq(p.getLiquidityIndex(), liqBefore);
    }

    // ---- D. transfer + segmented interest ----

    function testD_segmentedInterestAfterTransfer() public {
        (, ScaledPoolV2 p) = _makePool(true, 1e27); // 100%/yr
        vm.prank(alice);
        p.supply(1000e18);
        vm.prank(bob);
        p.borrow(900e18);
        // segment 1: 1y. util .9, liqRate .81 -> index 1.81 RAY
        vm.warp(block.timestamp + 365 days);
        uint256 p1 = p.getLiquidityIndex();
        assertEq(p1, 1.81e27);
        uint256 aliceClaim1 = p.balanceOf(alice);
        // alice transfers half her scaled to carol mid-period
        uint256 halfScaled = p.scaledSupplyOf(alice) / 2;
        vm.prank(alice);
        p.transferScaled(carol, halfScaled);
        assertEq(p.totalScaledSupply(), 1000e18); // conserved exactly
        // segment 2: another year at the new utilization
        vm.warp(block.timestamp + 365 days);
        uint256 p2 = p.getLiquidityIndex();
        assertGt(p2, p1);
        // segmented interest: alice held 1000e18 scaled in seg 1,
        // 500e18 in seg 2; carol held 0 then 500e18.
        uint256 aliceInterestSeg = (1000e18 * (p1 - RAY)) / RAY
            + (500e18 * (p2 - p1)) / RAY;
        uint256 carolInterestSeg = (500e18 * (p2 - p1)) / RAY;
        // claim = principal transferred-in + segmented interest,
        // up to balanceOf floor dust (<=1 wei per read)
        // alice kept half her seg-1 claim, then earned seg-2 interest
        // on the retained 500e18 scaled
        assertApproxEqAbs(p.balanceOf(alice), aliceClaim1 / 2 + (500e18 * (p2 - p1)) / RAY, 2);
        assertGt(aliceInterestSeg, (500e18 * (p2 - RAY)) / RAY); // she held more in seg 1
        assertApproxEqAbs(p.balanceOf(carol), (500e18 * p1) / RAY + carolInterestSeg, 2);
        // static formula for carol (final scaled x total delta)
        // overstates: she was not there for segment 1
        uint256 carolStatic = (500e18 * p2) / RAY;
        assertEq(carolStatic, p.balanceOf(carol)); // formula is exact
        uint256 carolStaticInterest = (500e18 * (p2 - RAY)) / RAY;
        assertGt(carolStaticInterest, carolInterestSeg); // attribution differs
        // sum of claims conserved against totalClaims up to dust
        assertApproxEqAbs(p.balanceOf(alice) + p.balanceOf(carol), p.totalClaims(), 2);
    }

    function testD_transferUnderlyingRoundsUpFixed() public {
        (, ScaledPoolV2 p) = _grownPool(true); // index 2.62 RAY
        uint256 aliceBefore = p.scaledSupplyOf(alice);
        vm.prank(alice);
        uint256 moved = p.transferUnderlying(carol, 3);
        assertEq(moved, 2); // ceil(3 / 2.62)
        assertEq(aliceBefore - p.scaledSupplyOf(alice), 2);
        assertEq(p.balanceOf(carol), 5); // floor(2 * 2.62), covers 3
        assertEq(p.totalScaledSupply(), 1000e18);
        // legacy half-up moves only 1 scaled; claim happens to equal
        // the 3 promised here, but the sender kept the extra scaled
        (, ScaledPoolV2 legacy) = _grownPool(false);
        vm.prank(alice);
        uint256 movedL = legacy.transferUnderlying(carol, 3);
        assertEq(movedL, 1);
        assertEq(legacy.balanceOf(carol), 3);
    }

    function testFuzzD_transferConservesScaledAndClaims(uint256 scaled, uint256 dt) public {
        scaled = bound(scaled, 1, 1000e18);
        dt = bound(dt, 0, 2 * 365 days);
        (, ScaledPoolV2 p) = _makePool(true, 0.5e27);
        vm.prank(alice);
        p.supply(1000e18);
        vm.prank(bob);
        p.borrow(500e18);
        vm.warp(block.timestamp + dt);
        uint256 claimsBefore = p.balanceOf(alice) + p.balanceOf(carol);
        vm.prank(alice);
        p.transferScaled(carol, scaled);
        assertEq(p.totalScaledSupply(), 1000e18);
        uint256 claimsAfter = p.balanceOf(alice) + p.balanceOf(carol);
        // two floor reads before, two after: drift <= 2 wei
        uint256 drift = claimsAfter >= claimsBefore
            ? claimsAfter - claimsBefore
            : claimsBefore - claimsAfter;
        assertLe(drift, 2);
    }
}
