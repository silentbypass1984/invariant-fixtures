// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @title LiquidationInvariantV2
/// @notice Single-file characterization of a minimal collateral/debt lending
///         liquidation state machine: oracle-priced collateral, LTV borrow cap,
///         liquidation threshold, close factor, liquidation bonus, health factor.
/// @dev Quantifier discipline (counterexamples first):
///      - "Liquidation improves health factor" is FALSE in general. With bonus b,
///        HF improves iff collateralValue / debt > 1 + b. Liquidatable means
///        collateralValue / debt < 1 / liquidationThreshold. Both can hold only
///        in the band (1+b, 1/LT). Deep underwater, liquidation makes HF worse
///        until collateral is exhausted and bad debt remains.
///      - HF == 1 exactly is NOT liquidatable (strict inequality, cross-multiplied
///        integers, no float dust).
///      - price == 0 freezes liquidation (revert), it does not seize everything.
///      - Self-liquidation is allowed and creates no free money: net wealth is
///        unchanged up to rounding dust, the "bonus" comes out of own collateral.
///      - closeFactor uses floor: a 1-wei debt has maxRepay == 0 and can never
///        be liquidated (dust debt is stuck, characterized below).
///
/// V2 review corrections (locally re-derived; sign checked by hand):
///      - Exact improvement condition is s/r < x (s = seized VALUE, r = repaid,
///        x = C/D), NOT x > 1.05. With delta = 1.05r - s >= 0 (seize-floor dust
///        or cap), x' - x = (r(x - 1.05) + delta) / (D - r). So delta > 0 can
///        improve x even at x <= 1.05, and x > 1.05 with delta = 0 is only the
///        dust-free special case.
///      - Multi-step closed form: N = C - 1.05D obeys N' = N + delta, hence
///        x_n - 1.05 = (D0/Dn)(x0 - 1.05) + (sum delta_k)/Dn. The delta sum
///        enters with a PLUS sign (the review summary's minus was wrong;
///        verified locally term by term). Dust only helps the borrower ratio.
///      - From x0 > 1.05, half-repay steps give x_n = 1.05 + 2^n (x0 - 1.05)
///        (dust-free), strictly increasing, exiting the liquidatable band
///        ONLY through the top (x >= 1.25), never falling back below 1.05.
///        Five steps to healthy iff x0 >= 1.05625; the band (1.05, 1.25)
///        alone implies NO step bound (x0 -> 1.05+ needs arbitrarily many).
///      - Interest breaks the V1 fund identity first: the first positive
///        interest accrual breaks pool + outstanding == seed. Correct form:
///        P + Da = S + I - W (I cumulative interest, W cumulative write-off),
///        NAV = P + min(C, Da) = S + I - W - max(0, Da - C). Socialized loss
///        per supplier L_j = (q_j/Q) W; written-off and on-book shortfall
///        must not be double-counted.
///      - Profit caliber: the 5% bound is a SETTLEMENT-price (oracle) bound,
///        sum(s_k - r_k) <= 0.05 sum(r_k) uncapped. At fair price p* vs oracle
///        p^, s*/r <= 1.05 * p*/p^: an undervalued oracle makes fair-value
///        profit exceed 5% without violating the settlement bound. The two
///        calibers must not be mixed.
///      - Aave-style reverse cap r_max = min(floor(D/2), floor(C/1.05)):
///        continuous model exhausts collateral leaving D - C/1.05; integer
///        model terminal guarantee FAILS when C < 1.05 wei (r_max = 0, stuck
///        with positive collateral and bad debt). Persistent bad-debt gap
///        does not imply collateral exhaustion.

contract MockERC20 {
    string public name;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public totalSupply;

    constructor(string memory name_) {
        name = name_;
    }

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
        totalSupply += amount;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        _move(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        require(allowed >= amount, "allowance");
        if (allowed != type(uint256).max) allowance[from][msg.sender] = allowed - amount;
        _move(from, to, amount);
        return true;
    }

    function _move(address from, address to, uint256 amount) internal {
        require(balanceOf[from] >= amount, "balance");
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
    }
}

contract MiniLendingV2 {
    MockERC20 public immutable collToken;
    MockERC20 public immutable debtToken;

    uint256 public constant BPS = 10_000;
    uint256 public constant MAX_LTV_BPS = 7_500; // borrow cap: 75% of collateral value
    uint256 public constant LIQ_THRESHOLD_BPS = 8_000; // liquidatable below 80% coverage
    uint256 public constant CLOSE_FACTOR_BPS = 5_000; // at most 50% of debt per liquidation
    uint256 public constant LIQ_BONUS_BPS = 500; // liquidator seizes repay * 1.05 in value

    /// @notice Debt-asset units per collateral unit, scaled by 1e18.
    uint256 public price;
    address public immutable oracle;

    mapping(address => uint256) public collateralOf;
    mapping(address => uint256) public debtOf;

    /// @notice Cumulative interest accrued into debt (ghost I) and cumulative
    ///         bad debt written off / socialized (ghost W). Fund identity:
    ///         poolBalance + totalDebt == seed + totalInterest - totalWrittenOff.
    uint256 public totalInterest;
    uint256 public totalWrittenOff;

    error NotOracle();
    error ZeroAmount();
    error PriceZero();
    error ExceedsLTV();
    error UnhealthyWithdraw();
    error InsufficientCollateral();
    error NotLiquidatable();
    error ExceedsCloseFactor();
    error NoDebt();
    error NoRepayCapacity();
    error ExceedsBadDebt();

    event PriceSet(uint256 price);
    event Deposit(address indexed user, uint256 amount);
    event Withdraw(address indexed user, uint256 amount);
    event Borrow(address indexed user, uint256 amount);
    event Repay(address indexed user, uint256 amount);
    event Liquidate(address indexed liquidator, address indexed user, uint256 repaid, uint256 seized);
    event AccrueInterest(address indexed user, uint256 interest);
    event WriteOff(address indexed user, uint256 amount);

    constructor(MockERC20 collToken_, MockERC20 debtToken_, uint256 price_) {
        collToken = collToken_;
        debtToken = debtToken_;
        price = price_;
        oracle = msg.sender;
    }

    function setPrice(uint256 price_) external {
        if (msg.sender != oracle) revert NotOracle();
        price = price_;
        emit PriceSet(price_);
    }

    function collateralValue(address user) public view returns (uint256) {
        return collateralOf[user] * price / 1e18;
    }

    /// @notice HF = collateralValue * LT / debt, scaled 1e18. type(uint256).max if no debt.
    function healthFactor(address user) public view returns (uint256) {
        uint256 debt = debtOf[user];
        if (debt == 0) return type(uint256).max;
        return collateralValue(user) * LIQ_THRESHOLD_BPS * 1e18 / (BPS * debt);
    }

    /// @notice Exact integer form: liquidatable iff value * LT < debt * BPS.
    ///         HF == 1e18 exactly is healthy.
    function isLiquidatable(address user) public view returns (bool) {
        uint256 debt = debtOf[user];
        if (debt == 0) return false;
        return collateralValue(user) * LIQ_THRESHOLD_BPS < debt * BPS;
    }

    function maxRepay(address user) public view returns (uint256) {
        return debtOf[user] * CLOSE_FACTOR_BPS / BPS; // floor: 1-wei debt -> 0
    }

    /// @notice Bad debt: debt exceeding full collateral value (not just LT coverage).
    function badDebtOf(address user) public view returns (uint256) {
        uint256 value = collateralValue(user);
        uint256 debt = debtOf[user];
        return debt > value ? debt - value : 0;
    }

    function depositCollateral(uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        collateralOf[msg.sender] += amount;
        collToken.transferFrom(msg.sender, address(this), amount);
        emit Deposit(msg.sender, amount);
    }

    function withdrawCollateral(uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        if (amount > collateralOf[msg.sender]) revert InsufficientCollateral();
        collateralOf[msg.sender] -= amount;
        if (debtOf[msg.sender] > 0 && isLiquidatable(msg.sender)) {
            collateralOf[msg.sender] += amount;
            revert UnhealthyWithdraw();
        }
        collToken.transfer(msg.sender, amount);
        emit Withdraw(msg.sender, amount);
    }

    function borrow(uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        if (price == 0) revert PriceZero();
        uint256 newDebt = debtOf[msg.sender] + amount;
        if (newDebt * BPS > collateralValue(msg.sender) * MAX_LTV_BPS) revert ExceedsLTV();
        debtOf[msg.sender] = newDebt;
        debtToken.transfer(msg.sender, amount);
        emit Borrow(msg.sender, amount);
    }

    function repay(uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        uint256 debt = debtOf[msg.sender];
        if (debt == 0) revert NoDebt();
        uint256 actual = amount > debt ? debt : amount;
        debtOf[msg.sender] = debt - actual;
        debtToken.transferFrom(msg.sender, address(this), actual);
        emit Repay(msg.sender, actual);
    }

    /// @notice Liquidate `user`, repaying `repayAmount` of their debt.
    /// @dev Seize is capped at the user's collateral; the liquidator still pays the
    ///      full repayAmount (deep-underwater liquidations can be net-negative for
    ///      the liquidator, and residual debt with zero collateral is bad debt).
    ///      Self-liquidation is permitted.
    function liquidate(address user, uint256 repayAmount) external returns (uint256 seized) {
        if (repayAmount == 0) revert ZeroAmount();
        if (price == 0) revert PriceZero();
        if (!isLiquidatable(user)) revert NotLiquidatable();
        if (repayAmount > maxRepay(user)) revert ExceedsCloseFactor();

        seized = repayAmount * (BPS + LIQ_BONUS_BPS) * 1e18 / (BPS * price);
        uint256 coll = collateralOf[user];
        if (seized > coll) seized = coll;

        debtOf[user] -= repayAmount;
        collateralOf[user] = coll - seized;
        debtToken.transferFrom(msg.sender, address(this), repayAmount);
        if (seized > 0) collToken.transfer(msg.sender, seized);
        emit Liquidate(msg.sender, user, repayAmount, seized);
    }

    /// @notice Accrue interest into a user's debt at rateBps of current debt.
    /// @dev No tokens move: Da and I rise together, breaking the V1 identity
    ///      pool + outstanding == seed at the first positive accrual.
    function accrueInterest(address user, uint256 rateBps) external returns (uint256 interest) {
        interest = debtOf[user] * rateBps / BPS;
        if (interest == 0) return 0;
        debtOf[user] += interest;
        totalInterest += interest;
        emit AccrueInterest(user, interest);
    }

    /// @notice Write off (socialize) up to the user's bad debt. Da falls, W
    ///         rises, no tokens move. Written-off shortfall leaves the book:
    ///         it must not be counted again in NAV's max(0, Da - C) term.
    function writeOff(address user, uint256 amount) external {
        if (amount == 0) revert ZeroAmount();
        if (amount > badDebtOf(user)) revert ExceedsBadDebt();
        debtOf[user] -= amount;
        totalWrittenOff += amount;
        emit WriteOff(user, amount);
    }

    /// @notice Aave-style reverse cap: repay is derived from collateral,
    ///         r_max = min(floor(D/2), floor(C / 1.05)), seize = 1.05 * r_max.
    /// @dev Continuous model: deep positions exhaust collateral in one call,
    ///      leaving debt D - C/1.05. Integer model: C < 1.05 wei of value
    ///      gives r_max == 0 and the position is stuck (NoRepayCapacity)
    ///      with positive collateral and positive bad debt.
    function aaveMaxRepay(address user) public view returns (uint256) {
        uint256 byClose = debtOf[user] * CLOSE_FACTOR_BPS / BPS;
        uint256 byCollateral = collateralValue(user) * BPS / (BPS + LIQ_BONUS_BPS);
        return byClose < byCollateral ? byClose : byCollateral;
    }

    function liquidateAave(address user) external returns (uint256 repaid, uint256 seized) {
        if (price == 0) revert PriceZero();
        if (!isLiquidatable(user)) revert NotLiquidatable();
        repaid = aaveMaxRepay(user);
        if (repaid == 0) revert NoRepayCapacity();
        seized = repaid * (BPS + LIQ_BONUS_BPS) * 1e18 / (BPS * price);
        uint256 coll = collateralOf[user];
        if (seized > coll) seized = coll;
        debtOf[user] -= repaid;
        collateralOf[user] = coll - seized;
        debtToken.transferFrom(msg.sender, address(this), repaid);
        if (seized > 0) collToken.transfer(msg.sender, seized);
        emit Liquidate(msg.sender, user, repaid, seized);
    }
}

contract LiquidationHandlerV2 is Test {
    MiniLendingV2 public lending;
    MockERC20 public coll;
    MockERC20 public debt;
    address[] public actors;
    address public liquidator;

    uint256 public okDeposit;
    uint256 public okBorrow;
    uint256 public okLiquidate;
    uint256 public okPriceMove;
    uint256 public ghostInterest; // I: cumulative interest, tracked independently
    uint256 public ghostWrittenOff; // W: cumulative write-off, tracked independently
    uint256 public okAccrue;
    uint256 public okWriteOff;

    constructor(
        MiniLendingV2 lending_,
        MockERC20 coll_,
        MockERC20 debt_,
        address[] memory actors_,
        address liquidator_
    ) {
        lending = lending_;
        coll = coll_;
        debt = debt_;
        actors = actors_;
        liquidator = liquidator_;
    }

    function actorCount() external view returns (uint256) {
        return actors.length;
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % actors.length];
    }

    function deposit(uint256 seed, uint256 amount) external {
        address user = _actor(seed);
        amount = bound(amount, 1, 1e21);
        vm.startPrank(user);
        try lending.depositCollateral(amount) {
            okDeposit++;
        } catch {}
        vm.stopPrank();
    }

    function withdraw(uint256 seed, uint256 amount) external {
        address user = _actor(seed);
        uint256 bal = lending.collateralOf(user);
        if (bal == 0) return;
        amount = bound(amount, 1, bal);
        vm.startPrank(user);
        try lending.withdrawCollateral(amount) {} catch {}
        vm.stopPrank();
    }

    function borrow(uint256 seed, uint256 amount) external {
        address user = _actor(seed);
        amount = bound(amount, 1, 1e24);
        vm.startPrank(user);
        try lending.borrow(amount) {
            okBorrow++;
            // Post-borrow LTV cap must hold at the current price, exact integers.
            assertLe(lending.debtOf(user) * lending.BPS(), lending.collateralValue(user) * lending.MAX_LTV_BPS());
        } catch {}
        vm.stopPrank();
    }

    function repay(uint256 seed, uint256 amount) external {
        address user = _actor(seed);
        uint256 d = lending.debtOf(user);
        if (d == 0) return;
        amount = bound(amount, 1, d);
        vm.startPrank(user);
        try lending.repay(amount) {} catch {}
        vm.stopPrank();
    }

    function priceMove(uint256 newPrice) external {
        newPrice = bound(newPrice, 1e15, 1e22); // 0.001 .. 10000, never zero here
        vm.prank(lending.oracle());
        lending.setPrice(newPrice);
        okPriceMove++;
    }

    function accrue(uint256 seed, uint256 rateBps) external {
        address user = _actor(seed);
        rateBps = bound(rateBps, 0, 5_000); // up to 50% per accrual
        uint256 interest = lending.accrueInterest(user, rateBps);
        ghostInterest += interest;
        if (interest > 0) okAccrue++;
    }

    function writeOff(uint256 seed, uint256 amount) external {
        address user = _actor(seed);
        uint256 bad = lending.badDebtOf(user);
        if (bad == 0) return;
        amount = bound(amount, 1, bad);
        try lending.writeOff(user, amount) {
            ghostWrittenOff += amount;
            okWriteOff++;
        } catch {}
    }

    function liquidate(uint256 seed, uint256 repayAmount, bool selfLiq) external {
        address user = _actor(seed);
        uint256 cap = lending.maxRepay(user);
        if (cap == 0) return;
        repayAmount = bound(repayAmount, 1, cap);
        bool wasLiquidatable = lending.isLiquidatable(user);
        address who = selfLiq ? user : liquidator;
        vm.startPrank(who);
        try lending.liquidate(user, repayAmount) {
            okLiquidate++;
            // A successful liquidation must have started from HF < 1.
            assertTrue(wasLiquidatable);
        } catch {}
        vm.stopPrank();
    }
}

contract LiquidationInvariantV2Test is StdInvariant, Test {
    MockERC20 internal coll;
    MockERC20 internal debt;
    MiniLendingV2 internal lending;
    LiquidationHandlerV2 internal handler;

    address internal alice = makeAddr("alice");
    address internal bob = makeAddr("bob");
    address internal carol = makeAddr("carol");
    address internal dave = makeAddr("dave"); // liquidator
    address[] internal actors;

    uint256 internal constant SEED_LIQUIDITY = 1e27;

    function setUp() public {
        coll = new MockERC20("COLL");
        debt = new MockERC20("DEBT");
        lending = new MiniLendingV2(coll, debt, 1e18); // price 1.0, test contract is oracle
        debt.mint(address(lending), SEED_LIQUIDITY);

        actors.push(alice);
        actors.push(bob);
        actors.push(carol);
        address[4] memory everyone = [alice, bob, carol, dave];
        for (uint256 i = 0; i < everyone.length; i++) {
            coll.mint(everyone[i], 1e27);
            debt.mint(everyone[i], 1e27);
            vm.startPrank(everyone[i]);
            coll.approve(address(lending), type(uint256).max);
            debt.approve(address(lending), type(uint256).max);
            vm.stopPrank();
        }

        handler = new LiquidationHandlerV2(lending, coll, debt, actors, dave);
        targetContract(address(handler));
    }

    // ---------- helpers ----------

    function _openPosition(address user, uint256 collAmount, uint256 borrowAmount) internal {
        vm.startPrank(user);
        lending.depositCollateral(collAmount);
        lending.borrow(borrowAmount);
        vm.stopPrank();
    }

    // ---------- unit: boundaries first ----------

    function test_HFExactlyOne_NotLiquidatable() public {
        _openPosition(alice, 100e18, 75e18); // max LTV at price 1
        lending.setPrice(0.9375e18); // value 93.75, HF = 93.75*0.8/75 = 1 exactly
        assertEq(lending.healthFactor(alice), 1e18);
        assertFalse(lending.isLiquidatable(alice));
        vm.prank(dave);
        vm.expectRevert(MiniLendingV2.NotLiquidatable.selector);
        lending.liquidate(alice, 1e18);
        // One tick below: liquidatable.
        lending.setPrice(0.9375e18 - 1);
        assertTrue(lending.isLiquidatable(alice));
    }

    function test_PriceZero_FreezesLiquidationAndBorrow() public {
        _openPosition(alice, 100e18, 75e18);
        lending.setPrice(0);
        assertEq(lending.healthFactor(alice), 0);
        assertTrue(lending.isLiquidatable(alice)); // view says yes...
        vm.prank(dave);
        vm.expectRevert(MiniLendingV2.PriceZero.selector); // ...but seize math reverts
        lending.liquidate(alice, 1e18);
        vm.prank(bob);
        vm.expectRevert(MiniLendingV2.PriceZero.selector);
        lending.borrow(1);
    }

    function test_DustDebt_Unliquidatable() public {
        _openPosition(alice, 2, 1); // borrow 1 wei at LTV (2*0.75 >= 1)
        lending.setPrice(0.5e18); // value 1, HF = 0.8 < 1
        assertTrue(lending.isLiquidatable(alice));
        assertEq(lending.maxRepay(alice), 0); // floor(1 * 50%) = 0
        vm.prank(dave);
        vm.expectRevert(MiniLendingV2.ExceedsCloseFactor.selector);
        lending.liquidate(alice, 1);
    }

    function test_CloseFactorCap() public {
        _openPosition(alice, 100e18, 75e18);
        lending.setPrice(0.9e18);
        assertEq(lending.maxRepay(alice), 37.5e18);
        vm.prank(dave);
        vm.expectRevert(MiniLendingV2.ExceedsCloseFactor.selector);
        lending.liquidate(alice, 37.5e18 + 1);
    }

    function test_SelfLiquidation_NoFreeMoney() public {
        _openPosition(alice, 100e18, 75e18);
        lending.setPrice(0.9e18); // value 90, HF = 0.96
        uint256 wealthBefore = debt.balanceOf(alice) + coll.balanceOf(alice) * 9 / 10 + lending.collateralValue(alice)
            - lending.debtOf(alice);
        vm.prank(alice);
        uint256 seized = lending.liquidate(alice, 37.5e18);
        assertEq(seized, 37.5e18 * 10500 * 1e18 / (10000 * 0.9e18));
        uint256 wealthAfter = debt.balanceOf(alice) + coll.balanceOf(alice) * 9 / 10 + lending.collateralValue(alice)
            - lending.debtOf(alice);
        // Bonus comes out of own collateral: wealth unchanged up to seize-floor dust.
        assertLe(wealthAfter, wealthBefore);
        assertGe(wealthAfter + 1e18, wealthBefore);
    }

    function test_DeepUnderwater_SeizeCapped_BadDebtRemains() public {
        _openPosition(alice, 100e18, 75e18);
        lending.setPrice(0.5e18); // value 50 < debt 75, bad debt 25 already
        assertEq(lending.badDebtOf(alice), 25e18);
        uint256 daveCollBefore = coll.balanceOf(dave);
        vm.prank(dave);
        uint256 seized = lending.liquidate(alice, 37.5e18);
        // Uncapped seize would be 37.5*1.05/0.5 = 78.75 coll; capped at 100? No:
        // 78.75 < 100, so full bonus seize happens and HF worsens (ratio 50/75 < 1.05).
        assertEq(seized, 78.75e18);
        assertEq(coll.balanceOf(dave) - daveCollBefore, 78.75e18);
        assertEq(lending.collateralOf(alice), 21.25e18);
        assertEq(lending.debtOf(alice), 37.5e18);
        // Second liquidation: value 10.625 vs debt 37.5, seize capped at remaining coll.
        vm.prank(dave);
        seized = lending.liquidate(alice, 18.75e18);
        assertEq(seized, 21.25e18); // capped: uncapped would be 39.375
        assertEq(lending.collateralOf(alice), 0);
        assertEq(lending.debtOf(alice), 18.75e18); // residual bad debt, socialized to LPs
        assertEq(lending.badDebtOf(alice), 18.75e18);
    }

    function test_CloseFactorConvergence_MildVsDeep() public {
        // Mild: price 0.9, ratio value/debt = 1.2 > 1.05, HF improves each step.
        _openPosition(alice, 100e18, 75e18);
        lending.setPrice(0.9e18);
        uint256 steps = 0;
        while (lending.isLiquidatable(alice) && steps < 50) {
            uint256 cap = lending.maxRepay(alice);
            vm.prank(dave);
            lending.liquidate(alice, cap);
            steps++;
        }
        assertFalse(lending.isLiquidatable(alice));
        assertGt(lending.collateralOf(alice), 0);
        assertLe(steps, 5);

        // Deep: price 0.6, ratio 0.8 < 1.05, HF worsens; converges to bad debt instead.
        lending.setPrice(1e18);
        _openPosition(bob, 100e18, 75e18);
        lending.setPrice(0.6e18);
        steps = 0;
        while (lending.collateralOf(bob) > 0 && steps < 50) {
            uint256 cap = lending.maxRepay(bob);
            if (cap == 0) break;
            vm.prank(dave);
            lending.liquidate(bob, cap);
            steps++;
        }
        assertEq(lending.collateralOf(bob), 0);
        assertGt(lending.debtOf(bob), 0); // bad debt is the terminal state
        assertLe(steps, 10);
    }

    // ---------- fuzz: exact bonus + HF direction band ----------

    function testFuzz_LiquidateExactBonusAndHFDirection(uint256 priceSeed, uint256 repaySeed) public {
        _openPosition(alice, 100e18, 75e18);
        uint256 p = bound(priceSeed, 0.5e18, 0.9374e18); // liquidatable band
        lending.setPrice(p);
        assertTrue(lending.isLiquidatable(alice));

        uint256 valueBefore = lending.collateralValue(alice);
        uint256 debtBefore = lending.debtOf(alice);
        uint256 hfBefore = lending.healthFactor(alice);
        uint256 repayAmount = bound(repaySeed, 1e18, lending.maxRepay(alice));

        uint256 expectedSeize = repayAmount * 10500 * 1e18 / (10000 * p);
        bool capped = expectedSeize > 100e18;
        if (capped) expectedSeize = 100e18;

        vm.prank(dave);
        uint256 seized = lending.liquidate(alice, repayAmount);
        assertEq(seized, expectedSeize);

        if (!capped) {
            // Liquidator profit in value: repay*5% minus seize-floor dust (< 1 coll wei value).
            uint256 seizeValue = seized * p / 1e18;
            assertGe(seizeValue + p / 1e18 + 1, repayAmount * 105 / 100);
            assertLe(seizeValue, repayAmount * 105 / 100);
            // HF direction: improves iff value/debt > 1.05 (exact cross-multiply,
            // allowing 1-wei HF rounding slack at the boundary).
            uint256 hfAfter = lending.healthFactor(alice);
            if (valueBefore * 100 > debtBefore * 105 + 1e18) {
                assertGt(hfAfter, hfBefore);
            } else if (valueBefore * 100 + 1e18 < debtBefore * 105) {
                assertLt(hfAfter, hfBefore);
            }
        }
        // Accounting identities after any single liquidation.
        assertEq(lending.debtOf(alice), debtBefore - repayAmount);
        assertEq(lending.collateralOf(alice), 100e18 - seized);
    }

    function testFuzz_BorrowNeverExceedsLTV(uint256 collSeed, uint256 borrowSeed, uint256 priceSeed) public {
        uint256 p = bound(priceSeed, 1e16, 1e22);
        lending.setPrice(p);
        uint256 collAmount = bound(collSeed, 1e18, 1e21);
        uint256 borrowAmount = bound(borrowSeed, 1, 1e24);
        vm.startPrank(alice);
        lending.depositCollateral(collAmount);
        try lending.borrow(borrowAmount) {
            assertLe(lending.debtOf(alice) * lending.BPS(), lending.collateralValue(alice) * lending.MAX_LTV_BPS());
        } catch {
            // Revert must be justified: requested debt really exceeds the cap.
            assertGt(borrowAmount * lending.BPS(), lending.collateralValue(alice) * lending.MAX_LTV_BPS());
        }
        vm.stopPrank();
    }

    // ---------- invariants ----------

    function invariant_CollateralConservation() public view {
        uint256 sumPositions;
        for (uint256 i = 0; i < actors.length; i++) {
            sumPositions += lending.collateralOf(actors[i]);
        }
        assertEq(coll.balanceOf(address(lending)), sumPositions);
    }

    function invariant_DebtAccounting() public view {
        // V2 identity with interest and write-off:
        //   P + Da = S + I - W
        // Ghost I/W are accumulated by the handler independently of the
        // contract's own totals; both must agree with the identity.
        uint256 sumDebt;
        uint256 sumValue;
        for (uint256 i = 0; i < actors.length; i++) {
            sumDebt += lending.debtOf(actors[i]);
            sumValue += lending.collateralValue(actors[i]);
        }
        uint256 pool = debt.balanceOf(address(lending));
        assertEq(handler.ghostInterest(), lending.totalInterest());
        assertEq(handler.ghostWrittenOff(), lending.totalWrittenOff());
        assertEq(pool + sumDebt + handler.ghostWrittenOff(), SEED_LIQUIDITY + handler.ghostInterest());
        // NAV identity: P + min(C, Da) = S + I - W - max(0, Da - C).
        uint256 minCD = sumValue < sumDebt ? sumValue : sumDebt;
        uint256 shortfall = sumDebt > sumValue ? sumDebt - sumValue : 0;
        assertEq(pool + minCD + shortfall + handler.ghostWrittenOff(), SEED_LIQUIDITY + handler.ghostInterest());
    }

    function invariant_TokenSupplyConservation() public view {
        uint256 collSum = coll.balanceOf(address(lending)) + coll.balanceOf(dave);
        uint256 debtSum = debt.balanceOf(address(lending)) + debt.balanceOf(dave);
        for (uint256 i = 0; i < actors.length; i++) {
            collSum += coll.balanceOf(actors[i]);
            debtSum += debt.balanceOf(actors[i]);
        }
        assertEq(collSum, coll.totalSupply());
        assertEq(debtSum, debt.totalSupply());
    }

    function invariant_LiquidatableIffHFBelowOne() public view {
        for (uint256 i = 0; i < actors.length; i++) {
            address user = actors[i];
            if (lending.debtOf(user) == 0) {
                assertFalse(lending.isLiquidatable(user));
                assertEq(lending.healthFactor(user), type(uint256).max);
            } else {
                assertEq(lending.isLiquidatable(user), lending.healthFactor(user) < 1e18);
            }
        }
    }

    function invariant_BadDebtExactBound() public view {
        // Bad debt per user is exactly max(0, debt - value); aggregate bad debt can
        // never exceed aggregate debt, and zero-collateral debt is entirely bad.
        uint256 sumBad;
        uint256 sumDebt;
        for (uint256 i = 0; i < actors.length; i++) {
            address user = actors[i];
            uint256 value = lending.collateralValue(user);
            uint256 d = lending.debtOf(user);
            assertEq(lending.badDebtOf(user), d > value ? d - value : 0);
            if (lending.collateralOf(user) == 0) assertEq(lending.badDebtOf(user), d);
            sumBad += lending.badDebtOf(user);
            sumDebt += d;
        }
        assertLe(sumBad, sumDebt);
    }

    // ---------- V2: exact improvement condition s/r < x ----------

    function test_ExactImprovement_DeltaPositive_XBelow105_StillImproves() public {
        // x = 1.02 < 1.05, yet liquidation improves x because seize-floor dust
        // delta = 1.05r - s = 10.5 - 9 = 1.5 > r(1.05 - x) = 0.3.
        lending.setPrice(4e18);
        _openPosition(alice, 34, 100); // value 136, borrow 100
        lending.setPrice(3e18); // C = 102, D = 100, x = 1.02
        assertEq(lending.collateralValue(alice), 102);
        vm.prank(dave);
        uint256 seized = lending.liquidate(alice, 10);
        assertEq(seized, 3); // floor(10.5 / 3) = 3 units, seized value s = 9
        assertEq(lending.collateralValue(alice), 93);
        assertEq(lending.debtOf(alice), 90);
        // x' = 93/90 = 1.0333 > 1.02 = x, exact cross-multiply.
        assertGt(uint256(93 * 100), uint256(102 * 90));
        // s/r = 0.9 < x = 1.02 is the exact condition that fired.
        assertLt(uint256(9 * 100), uint256(102 * 10));

        // x = 1.05 exactly also improves when delta > 0.
        lending.setPrice(4e18);
        _openPosition(bob, 35, 100);
        lending.setPrice(3e18); // C = 105, D = 100, x = 1.05
        vm.prank(dave);
        seized = lending.liquidate(bob, 10);
        assertEq(seized, 3);
        assertEq(lending.collateralValue(bob), 96);
        assertGt(uint256(96 * 100), uint256(105 * 90)); // 1.0667 > 1.05
    }

    function testFuzz_ExactImprovementCondition(uint256 priceSeed, uint256 repaySeed) public {
        _openPosition(alice, 200e18, 100e18);
        uint256 p = bound(priceSeed, 0.4e18, 0.62e18); // x = 2p in [0.8, 1.24]
        lending.setPrice(p);
        assertTrue(lending.isLiquidatable(alice));
        uint256 c = lending.collateralValue(alice);
        uint256 d = lending.debtOf(alice);
        uint256 collBefore = lending.collateralOf(alice);
        uint256 r = bound(repaySeed, 1e18, lending.maxRepay(alice));
        vm.prank(dave);
        uint256 seized = lending.liquidate(alice, r);
        uint256 cAfter = lending.collateralValue(alice);
        uint256 dAfter = lending.debtOf(alice);
        uint256 sValue = c - cAfter; // actual seized value removed
        // x' > x  iff  s/r < x  iff  D*s < C*r. Exact, no 1.05 anywhere.
        assertEq(cAfter * d > c * dAfter, d * sValue < c * r);
        assertEq(cAfter * d == c * dAfter, d * sValue == c * r);
        if (seized < collBefore) {
            // Uncapped: delta = 1.05r - s >= 0 (scaled x100), up to the
            // collateralValue floor dust: s = floor(Kp) - floor(K'p) can
            // exceed seized*p by < 1 wei, i.e. 100 scaled units.
            assertGe(105 * r + 100, 100 * sValue);
        }
    }

    // ---------- V2: multi-step monotonic, exits only through the top ----------

    function testFuzz_MultiStepMonotonic_ExitsOnlyThroughTop(uint256 priceSeed) public {
        _openPosition(alice, 200e18, 100e18);
        uint256 p = bound(priceSeed, 0.5255e18, 0.62e18); // x0 in (1.051, 1.24]
        lending.setPrice(p);
        assertTrue(lending.isLiquidatable(alice));
        int256 n100Start = int256(100 * lending.collateralValue(alice)) - int256(105 * lending.debtOf(alice));
        int256 sumDelta100 = 0;
        uint256 steps = 0;
        while (lending.isLiquidatable(alice) && steps < 40) {
            uint256 c = lending.collateralValue(alice);
            uint256 d = lending.debtOf(alice);
            uint256 r = lending.maxRepay(alice);
            vm.prank(dave);
            lending.liquidate(alice, r);
            uint256 cAfter = lending.collateralValue(alice);
            uint256 dAfter = lending.debtOf(alice);
            // Strictly increasing ratio, never falls back to/below 1.05.
            assertGt(cAfter * d, c * dAfter);
            assertGt(100 * cAfter, 105 * dAfter);
            sumDelta100 += int256(105 * r) - int256(100 * (c - cAfter));
            steps++;
        }
        assertFalse(lending.isLiquidatable(alice));
        // Exit only through the top: x >= 1.25 (healthy), debt still positive.
        assertGe(100 * lending.collateralValue(alice), 125 * lending.debtOf(alice));
        assertGt(lending.debtOf(alice), 0);
        assertLe(steps, 9); // x0 > 1.051 needs at most 8 dust-free steps
        // Closed form with PLUS delta sign: N_n = N_0 + sum delta_k (x100 scale).
        int256 n100End = int256(100 * lending.collateralValue(alice)) - int256(105 * lending.debtOf(alice));
        assertEq(n100End, n100Start + sumDelta100);
        assertGe(sumDelta100, 0);
    }

    function test_FiveStepBound_X0Threshold105625() public {
        // x0 = 1.05625 exactly: healthy within 5 half-repay steps.
        _openPosition(alice, 200e18, 100e18);
        lending.setPrice(0.528125e18); // C = 105.625e18, x0 = 1.05625
        uint256 steps = 0;
        while (lending.isLiquidatable(alice) && steps < 10) {
            uint256 cap = lending.maxRepay(alice);
            vm.prank(dave);
            lending.liquidate(alice, cap);
            steps++;
        }
        assertFalse(lending.isLiquidatable(alice));
        assertLe(steps, 5);

        // x0 = 1.055 < 1.05625: still liquidatable after exactly 5 steps
        // (x5 = 1.05 + 32*0.005 = 1.21 < 1.25), healthy on the 6th.
        lending.setPrice(1e18);
        _openPosition(bob, 200e18, 100e18);
        lending.setPrice(0.5275e18); // C = 105.5e18, x0 = 1.055
        for (uint256 i = 0; i < 5; i++) {
            assertTrue(lending.isLiquidatable(bob));
            uint256 cap = lending.maxRepay(bob);
            vm.prank(dave);
            lending.liquidate(bob, cap);
        }
        assertTrue(lending.isLiquidatable(bob));
        uint256 cap6 = lending.maxRepay(bob);
        vm.prank(dave);
        lending.liquidate(bob, cap6);
        assertFalse(lending.isLiquidatable(bob));
    }

    // ---------- V2: interest identity P + Da = S + I - W, NAV ----------

    function test_InterestBreaksV1Identity_NewIdentityAndNAV() public {
        _openPosition(alice, 100e18, 75e18);
        uint256 pool = debt.balanceOf(address(lending));
        assertEq(pool + lending.debtOf(alice), SEED_LIQUIDITY); // V1 identity
        uint256 interest = lending.accrueInterest(alice, 1_000); // 10%
        assertEq(interest, 7.5e18);
        pool = debt.balanceOf(address(lending));
        // First positive accrual breaks V1; new identity holds with I.
        assertGt(pool + lending.debtOf(alice), SEED_LIQUIDITY);
        assertEq(pool + lending.debtOf(alice), SEED_LIQUIDITY + lending.totalInterest());
        // NAV at price 1: C = 100 > Da = 82.5, no shortfall.
        assertEq(pool + lending.debtOf(alice), SEED_LIQUIDITY + interest);

        lending.setPrice(0.5e18); // C = 50, Da = 82.5, shortfall 32.5
        uint256 nav = pool + 50e18;
        assertEq(nav, SEED_LIQUIDITY + interest - 32.5e18);
        // Write off the full bad debt: Da = 50, W = 32.5, NAV unchanged,
        // shortfall term now zero (no double counting).
        lending.writeOff(alice, 32.5e18);
        assertEq(lending.debtOf(alice), 50e18);
        assertEq(pool + lending.debtOf(alice), SEED_LIQUIDITY + lending.totalInterest() - lending.totalWrittenOff());
        assertEq(pool + 50e18, SEED_LIQUIDITY + interest - lending.totalWrittenOff());
        assertEq(lending.badDebtOf(alice), 0);
    }

    // ---------- V2: profit caliber, settlement vs fair price ----------

    function test_ProfitCaliber_SettlementBoundVsFairPrice() public {
        _openPosition(alice, 100e18, 75e18);
        lending.setPrice(0.9e18); // oracle p^ = 0.9
        vm.prank(dave);
        uint256 seized = lending.liquidate(alice, 37.5e18);
        uint256 settleValue = seized * 0.9e18 / 1e18;
        // Settlement caliber: profit exactly 5% of repay (uncapped).
        assertEq(settleValue, 37.5e18 * 105 / 100);
        // Fair price p* = 1.8 = 2 * p^: s*/r = 1.05 * p*/p^ = 2.1, profit 110%.
        uint256 fairValue = seized * 1.8e18 / 1e18;
        assertEq(fairValue, 37.5e18 * 210 / 100);
        assertGt(fairValue - 37.5e18, 37.5e18 * 5 / 100);
    }

    // ---------- V2: Aave reverse cap, terminal + integer failure ----------

    function test_AaveVariant_DeepTerminalExhaustion() public {
        _openPosition(alice, 100e18, 75e18);
        lending.setPrice(0.3e18); // C = 30, D = 75, x = 0.4
        uint256 expectedR = lending.collateralValue(alice) * 10_000 / 10_500; // floor(C/1.05) < D/2
        assertEq(lending.aaveMaxRepay(alice), expectedR);
        vm.prank(dave);
        (uint256 repaid, uint256 seized) = lending.liquidateAave(alice);
        assertEq(repaid, expectedR);
        assertGe(seized, 100e18 - 10); // collateral exhausted up to dust
        assertLe(lending.collateralOf(alice), 10);
        // Remaining debt = D - C/1.05 up to integer dust.
        assertEq(lending.debtOf(alice), 75e18 - expectedR);
        assertGt(lending.badDebtOf(alice), 46e18);
    }

    function test_AaveVariant_IntegerFailure_CBelow105Wei_Stuck() public {
        _openPosition(bob, 2, 1); // price 1: borrow 1 wei
        lending.accrueInterest(bob, 10_000); // +100%: debt 2 wei
        lending.setPrice(0.5e18); // C = 1 wei of value < 1.05 wei, D = 2
        assertEq(lending.collateralValue(bob), 1);
        assertEq(lending.badDebtOf(bob), 1);
        assertTrue(lending.isLiquidatable(bob));
        // floor(C / 1.05) = 0: no positive repay capacity, terminal guarantee
        // fails; positive collateral and bad debt persist together.
        assertEq(lending.aaveMaxRepay(bob), 0);
        vm.prank(dave);
        vm.expectRevert(MiniLendingV2.NoRepayCapacity.selector);
        lending.liquidateAave(bob);
        assertEq(lending.collateralOf(bob), 2);
        assertEq(lending.debtOf(bob), 2);
    }

    function test_BadDebtGapPersists_CollateralNotExhausted() public {
        // x = 0.8 < 1: every s >= r liquidation worsens x, so a rational
        // liquidator can stop with positive collateral AND positive bad debt.
        _openPosition(alice, 100e18, 75e18);
        lending.setPrice(0.6e18); // C = 60, D = 75
        assertEq(lending.badDebtOf(alice), 15e18);
        vm.prank(dave);
        lending.liquidate(alice, 10e18); // seize value 10.5
        assertEq(lending.collateralValue(alice), 49.5e18);
        assertEq(lending.debtOf(alice), 65e18);
        assertLt(uint256(495 * 75), uint256(60 * 650)); // x worsened: 0.7615 < 0.8
        assertGt(lending.collateralOf(alice), 0);
        assertEq(lending.badDebtOf(alice), 15.5e18); // gap grew, not exhausted
    }
}
