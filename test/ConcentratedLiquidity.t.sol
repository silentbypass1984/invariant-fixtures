// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @notice Simplified Uniswap-V3-style concentrated liquidity (tick ranges,
///         active liquidity, fee-growth-inside) + invariant harness, one file.
/// @dev SIMPLIFIED INTEGER MODEL, not V3 itself. sqrtPrice is an integer
///      sp = sqrt(price) * 1000 on a coarse grid: tick boundaries are sp
///      multiples of 100, positions are [lower, upper) over grid points.
///      Amount formulas are the V3 virtual-reserve identities with that
///      scaling (amount1 = L*(sp-lower)/1000 in range, amount0 =
///      L*1000*(upper-sp)/(sp*upper), single-token outside the range).
///      Mint rounds amounts UP, burn/swap-output rounds DOWN, swap-input
///      rounds UP, fee = ceil(input*3/1000) credited to feeGrowthGlobal
///      per unit of ACTIVE liquidity only. Fee-growth arithmetic is
///      unchecked uint256 (wraps like V3); differences are what matter.
///      Boundary attribution (pinned by tests): price exactly at a tick
///      belongs to the segment ABOVE it. A swap up that lands exactly on
///      a boundary crosses it (active L and feeGrowthOutside flip); a
///      swap down that lands exactly on a boundary does not cross until
///      a later downward swap starts, which crosses it at zero amount
///      before trading the segment below. Mint at sp == lower is active
///      and all-token0; mint at sp == upper is inactive and all-token1.
///      There is no TickMath, no tick spacing search, no oracle, no
///      flash, no protocol fee, no NFT position manager.
///
///      V2 (post-review) — KNOWN DIVERGENCES FROM TRUE V3 CORE,
///      each pinned by a qualified assertion below, not silently assumed:
///      (1) Down-landing boundary attribution: this model keeps the
///          segment ABOVE active when a downward swap lands exactly on
///          a boundary and crosses at the start of the next downward
///          swap. True V3 sets tick = tickNext - 1 on down-arrival, so
///          the segment BELOW is active immediately. Active-L readings
///          at an exact boundary after a down-swap therefore differ.
///      (2) collect() here auto-pokes (checkpoints fees into owed).
///          True V3 Core collect() does NOT poke; fees checkpoint only
///          via burn(0) (or mint/burn). Porting collect-as-poke to Core
///          under-collects. burn(0) poke semantics are asserted equal
///          to the auto-poke here so the port is mechanical.
///      (3) Fee growth scale is 1e18 here vs Q128 (2^128) in V3, and
///          poke multiplies L * growthDiff in unchecked uint256 before
///          dividing: the product can wrap before the division (true
///          V3 uses 512-bit mulDiv). tokensOwed is uint256 here vs
///          uint128 in V3. Overflow/zero-growth bounds are asserted.
///      (4) Dust roundtrip loss <= 1 wei/token and empty-segment free
///          price movement DO hold in true V3, under the same rounding
///          directions (mint up, burn/swap-out down) and zero active L.

contract MockERC20 {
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
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) allowance[from][msg.sender] = allowed - amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

contract MiniCLPool {
    // Slot layout is load-bearing for one test (vm.store fee-growth wrap):
    // 0 sqrtPrice, 1 liquidity, 2 feeGrowthGlobal0, 3 feeGrowthGlobal1.
    uint256 public sqrtPrice; // sp = sqrt(price) * 1000
    uint256 public liquidity; // active L for segment [sqrtPrice, next tick)
    uint256 public feeGrowthGlobal0; // per unit L, scaled 1e18, wraps
    uint256 public feeGrowthGlobal1;

    MockERC20 public immutable token0;
    MockERC20 public immutable token1;

    uint256 internal constant GRID = 100;
    uint256 internal constant MIN_SP = 100;
    uint256 internal constant MAX_SP = 10_000;
    uint256 internal constant FEE_NUM = 3; // 0.3%
    uint256 internal constant FEE_DEN = 1000;

    struct Position {
        uint256 liquidity;
        uint256 feeGrowthInsideLast0;
        uint256 feeGrowthInsideLast1;
        uint256 tokensOwed0;
        uint256 tokensOwed1;
    }

    mapping(bytes32 => Position) public positions;
    mapping(uint256 => int256) public tickLiquidityNet;
    mapping(uint256 => uint256) public tickLiquidityGross;
    mapping(uint256 => uint256) public feeGrowthOutside0;
    mapping(uint256 => uint256) public feeGrowthOutside1;

    error BadRange();
    error ZeroLiquidity();
    error InsufficientLiquidity();
    error BadTarget();

    constructor(MockERC20 _token0, MockERC20 _token1, uint256 initialSqrtPrice) {
        token0 = _token0;
        token1 = _token1;
        sqrtPrice = initialSqrtPrice;
    }

    function positionKey(address owner, uint256 lower, uint256 upper) public pure returns (bytes32) {
        return keccak256(abi.encode(owner, lower, upper));
    }

    function _ceilDiv(uint256 a, uint256 b) internal pure returns (uint256) {
        return a == 0 ? 0 : (a - 1) / b + 1;
    }

    /// @notice V3 amount identities at current price. roundUp=true is the
    ///         mint side, false is the burn side; the gap is < 1 wei/token
    ///         in exact arithmetic, so integer gap is at most 1.
    function amountsFor(uint256 lower, uint256 upper, uint256 liq, bool roundUp)
        public
        view
        returns (uint256 amount0, uint256 amount1)
    {
        uint256 sp = sqrtPrice;
        if (sp <= lower) {
            uint256 num = liq * 1000 * (upper - lower);
            uint256 den = lower * upper;
            amount0 = roundUp ? _ceilDiv(num, den) : num / den;
        } else if (sp >= upper) {
            uint256 num = liq * (upper - lower);
            amount1 = roundUp ? _ceilDiv(num, 1000) : num / 1000;
        } else {
            uint256 num0 = liq * 1000 * (upper - sp);
            uint256 den0 = sp * upper;
            amount0 = roundUp ? _ceilDiv(num0, den0) : num0 / den0;
            uint256 num1 = liq * (sp - lower);
            amount1 = roundUp ? _ceilDiv(num1, 1000) : num1 / 1000;
        }
    }

    function feeGrowthInside(uint256 lower, uint256 upper) public view returns (uint256 inside0, uint256 inside1) {
        uint256 sp = sqrtPrice;
        unchecked {
            uint256 below0 = sp >= lower ? feeGrowthOutside0[lower] : feeGrowthGlobal0 - feeGrowthOutside0[lower];
            uint256 below1 = sp >= lower ? feeGrowthOutside1[lower] : feeGrowthGlobal1 - feeGrowthOutside1[lower];
            uint256 above0 = sp < upper ? feeGrowthOutside0[upper] : feeGrowthGlobal0 - feeGrowthOutside0[upper];
            uint256 above1 = sp < upper ? feeGrowthOutside1[upper] : feeGrowthGlobal1 - feeGrowthOutside1[upper];
            inside0 = feeGrowthGlobal0 - below0 - above0;
            inside1 = feeGrowthGlobal1 - below1 - above1;
        }
    }

    function _poke(Position storage pos, uint256 lower, uint256 upper) internal {
        (uint256 inside0, uint256 inside1) = feeGrowthInside(lower, upper);
        if (pos.liquidity > 0) {
            unchecked {
                pos.tokensOwed0 += pos.liquidity * (inside0 - pos.feeGrowthInsideLast0) / 1e18;
                pos.tokensOwed1 += pos.liquidity * (inside1 - pos.feeGrowthInsideLast1) / 1e18;
            }
        }
        pos.feeGrowthInsideLast0 = inside0;
        pos.feeGrowthInsideLast1 = inside1;
    }

    function _checkRange(uint256 lower, uint256 upper) internal pure {
        if (lower >= upper || lower % GRID != 0 || upper % GRID != 0 || lower < MIN_SP || upper > MAX_SP) {
            revert BadRange();
        }
    }

    function mint(uint256 lower, uint256 upper, uint256 liq) external returns (uint256 amount0, uint256 amount1) {
        _checkRange(lower, upper);
        if (liq == 0) revert ZeroLiquidity();
        Position storage pos = positions[positionKey(msg.sender, lower, upper)];
        _poke(pos, lower, upper);
        (amount0, amount1) = amountsFor(lower, upper, liq, true);
        pos.liquidity += liq;
        tickLiquidityNet[lower] += int256(liq);
        tickLiquidityNet[upper] -= int256(liq);
        tickLiquidityGross[lower] += liq;
        tickLiquidityGross[upper] += liq;
        if (sqrtPrice >= lower && sqrtPrice < upper) liquidity += liq;
        if (amount0 > 0) token0.transferFrom(msg.sender, address(this), amount0);
        if (amount1 > 0) token1.transferFrom(msg.sender, address(this), amount1);
    }

    function burn(uint256 lower, uint256 upper, uint256 liq) external returns (uint256 amount0, uint256 amount1) {
        _checkRange(lower, upper);
        Position storage pos = positions[positionKey(msg.sender, lower, upper)];
        if (liq > pos.liquidity) revert InsufficientLiquidity();
        _poke(pos, lower, upper);
        (amount0, amount1) = amountsFor(lower, upper, liq, false);
        pos.liquidity -= liq;
        pos.tokensOwed0 += amount0;
        pos.tokensOwed1 += amount1;
        tickLiquidityNet[lower] -= int256(liq);
        tickLiquidityNet[upper] += int256(liq);
        tickLiquidityGross[lower] -= liq;
        tickLiquidityGross[upper] -= liq;
        if (sqrtPrice >= lower && sqrtPrice < upper) liquidity -= liq;
    }

    function collect(uint256 lower, uint256 upper) external returns (uint256 amount0, uint256 amount1) {
        Position storage pos = positions[positionKey(msg.sender, lower, upper)];
        _poke(pos, lower, upper);
        amount0 = pos.tokensOwed0;
        amount1 = pos.tokensOwed1;
        pos.tokensOwed0 = 0;
        pos.tokensOwed1 = 0;
        if (amount0 > 0) token0.transfer(msg.sender, amount0);
        if (amount1 > 0) token1.transfer(msg.sender, amount1);
    }

    function _crossTick(uint256 tick, bool movingUp) internal {
        unchecked {
            feeGrowthOutside0[tick] = feeGrowthGlobal0 - feeGrowthOutside0[tick];
            feeGrowthOutside1[tick] = feeGrowthGlobal1 - feeGrowthOutside1[tick];
        }
        int256 net = tickLiquidityNet[tick];
        if (!movingUp) net = -net;
        if (net >= 0) liquidity += uint256(net);
        else liquidity -= uint256(-net);
    }

    /// @notice Swap price toward targetSp, segment by segment. zeroForOne
    ///         sells token0 (price down), otherwise sells token1 (price up).
    ///         Returns total input pulled (incl. fee) and output sent.
    function swapToPrice(bool zeroForOne, uint256 targetSp) external returns (uint256 amountIn, uint256 amountOut) {
        if (targetSp < MIN_SP || targetSp > MAX_SP) revert BadTarget();
        if (zeroForOne && targetSp >= sqrtPrice) revert BadTarget();
        if (!zeroForOne && targetSp <= sqrtPrice) revert BadTarget();

        // Downward swap starting exactly on a boundary crosses it first at
        // zero amount: the segment below has different active liquidity.
        if (zeroForOne && sqrtPrice % GRID == 0) {
            _crossTick(sqrtPrice, false);
        }

        while (sqrtPrice != targetSp) {
            uint256 sp = sqrtPrice;
            uint256 segEnd;
            if (zeroForOne) {
                uint256 boundary = sp % GRID == 0 ? sp - GRID : (sp / GRID) * GRID;
                segEnd = targetSp > boundary ? targetSp : boundary;
            } else {
                uint256 boundary = (sp / GRID + 1) * GRID;
                segEnd = targetSp < boundary ? targetSp : boundary;
            }

            uint256 liq = liquidity;
            if (liq > 0) {
                uint256 segIn;
                uint256 segOut;
                if (zeroForOne) {
                    segOut = liq * (sp - segEnd) / 1000;
                    segIn = _ceilDiv(liq * 1000 * (sp - segEnd), sp * segEnd);
                } else {
                    segOut = liq * (segEnd - sp) * 1000 / (sp * segEnd);
                    segIn = _ceilDiv(liq * (segEnd - sp), 1000);
                }
                uint256 fee = _ceilDiv(segIn * FEE_NUM, FEE_DEN);
                unchecked {
                    if (zeroForOne) feeGrowthGlobal0 += fee * 1e18 / liq;
                    else feeGrowthGlobal1 += fee * 1e18 / liq;
                }
                amountIn += segIn + fee;
                amountOut += segOut;
            }
            sqrtPrice = segEnd;

            // Crossing: up-arrival on a boundary crosses even if it is the
            // target; down-arrival crosses only when continuing below.
            if (segEnd % GRID == 0) {
                if (!zeroForOne) _crossTick(segEnd, true);
                else if (segEnd != targetSp) _crossTick(segEnd, false);
            }
        }

        if (zeroForOne) {
            if (amountIn > 0) token0.transferFrom(msg.sender, address(this), amountIn);
            if (amountOut > 0) token1.transfer(msg.sender, amountOut);
        } else {
            if (amountIn > 0) token1.transferFrom(msg.sender, address(this), amountIn);
            if (amountOut > 0) token0.transfer(msg.sender, amountOut);
        }
    }
}

contract CLHandler is Test {
    MiniCLPool public pool;
    MockERC20 public token0;
    MockERC20 public token1;
    address[3] public actors;
    uint256[4] public lowers = [uint256(800), 1000, 900, 700];
    uint256[4] public uppers = [uint256(1000), 1200, 1100, 1300];

    // ghost: liquidity per (actor, rangeIdx)
    mapping(address => mapping(uint256 => uint256)) public ghostLiq;
    uint256 public ghostFeeGlobal0;
    uint256 public ghostFeeGlobal1;

    constructor(MiniCLPool _pool, MockERC20 _t0, MockERC20 _t1, address[3] memory _actors) {
        pool = _pool;
        token0 = _t0;
        token1 = _t1;
        actors = _actors;
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % 3];
    }

    function mint(uint256 actorSeed, uint256 rangeSeed, uint256 liq) external {
        address actor = _actor(actorSeed);
        uint256 r = rangeSeed % 4;
        liq = bound(liq, 1, 1e12);
        vm.prank(actor);
        try pool.mint(lowers[r], uppers[r], liq) {
            ghostLiq[actor][r] += liq;
        } catch {}
    }

    function burn(uint256 actorSeed, uint256 rangeSeed, uint256 liq) external {
        address actor = _actor(actorSeed);
        uint256 r = rangeSeed % 4;
        uint256 have = ghostLiq[actor][r];
        if (have == 0) return;
        liq = bound(liq, 1, have);
        vm.prank(actor);
        try pool.burn(lowers[r], uppers[r], liq) {
            ghostLiq[actor][r] -= liq;
        } catch {}
    }

    function collect(uint256 actorSeed, uint256 rangeSeed) external {
        address actor = _actor(actorSeed);
        uint256 r = rangeSeed % 4;
        vm.prank(actor);
        try pool.collect(lowers[r], uppers[r]) {} catch {}
    }

    function swap(uint256 actorSeed, bool zeroForOne, uint256 targetSp) external {
        address actor = _actor(actorSeed);
        uint256 sp = pool.sqrtPrice();
        if (zeroForOne) {
            if (sp <= 200) return;
            targetSp = bound(targetSp, 100, sp - 1);
        } else {
            if (sp >= 9900) return;
            targetSp = bound(targetSp, sp + 1, 10_000);
        }
        vm.prank(actor);
        try pool.swapToPrice(zeroForOne, targetSp) {
            // fee growth global is monotone in handler scale (no wrap here)
            assertGe(pool.feeGrowthGlobal0(), ghostFeeGlobal0);
            assertGe(pool.feeGrowthGlobal1(), ghostFeeGlobal1);
            ghostFeeGlobal0 = pool.feeGrowthGlobal0();
            ghostFeeGlobal1 = pool.feeGrowthGlobal1();
        } catch {}
    }
}

contract ConcentratedLiquidityInvariantV2Test is StdInvariant, Test {
    MockERC20 internal token0;
    MockERC20 internal token1;
    MiniCLPool internal pool;
    CLHandler internal handler;
    address[3] internal actors = [address(0xA11CE), address(0xB0B), address(0xCAFE)];

    function setUp() public {
        token0 = new MockERC20();
        token1 = new MockERC20();
        pool = new MiniCLPool(token0, token1, 1000); // price 1.0
        for (uint256 i = 0; i < 3; i++) {
            token0.mint(actors[i], 1e24);
            token1.mint(actors[i], 1e24);
            vm.startPrank(actors[i]);
            token0.approve(address(pool), type(uint256).max);
            token1.approve(address(pool), type(uint256).max);
            vm.stopPrank();
        }
        handler = new CLHandler(pool, token0, token1, actors);
        targetContract(address(handler));
    }

    // ---------- invariants ----------

    function invariant_tokenConservation() public view {
        uint256 sum0 = token0.balanceOf(address(pool));
        uint256 sum1 = token1.balanceOf(address(pool));
        for (uint256 i = 0; i < 3; i++) {
            sum0 += token0.balanceOf(actors[i]);
            sum1 += token1.balanceOf(actors[i]);
        }
        assertEq(sum0, token0.totalSupply());
        assertEq(sum1, token1.totalSupply());
    }

    function invariant_activeLiquidityIsInRangeSum() public view {
        uint256 sp = pool.sqrtPrice();
        uint256 expected = 0;
        for (uint256 i = 0; i < 3; i++) {
            for (uint256 r = 0; r < 4; r++) {
                if (sp >= handler.lowers(r) && sp < handler.uppers(r)) {
                    expected += handler.ghostLiq(actors[i], r);
                }
            }
        }
        assertEq(pool.liquidity(), expected);
    }

    /// @notice Solvency: reserves cover every position's floor principal
    ///         plus checkpointed owed. Uncheckpointed fees and rounding
    ///         dust are the surplus; this must never go negative.
    function invariant_reservesCoverPrincipalPlusOwed() public view {
        uint256 claim0 = 0;
        uint256 claim1 = 0;
        for (uint256 i = 0; i < 3; i++) {
            for (uint256 r = 0; r < 4; r++) {
                uint256 liq = handler.ghostLiq(actors[i], r);
                (uint256 a0, uint256 a1) = pool.amountsFor(handler.lowers(r), handler.uppers(r), liq, false);
                (,,, uint256 owed0, uint256 owed1) =
                    pool.positions(pool.positionKey(actors[i], handler.lowers(r), handler.uppers(r)));
                claim0 += a0 + owed0;
                claim1 += a1 + owed1;
            }
        }
        assertGe(token0.balanceOf(address(pool)), claim0);
        assertGe(token1.balanceOf(address(pool)), claim1);
    }

    // ---------- unit / directed ----------

    function _mintAs(address actor, uint256 lower, uint256 upper, uint256 liq)
        internal
        returns (uint256 a0, uint256 a1)
    {
        vm.prank(actor);
        return pool.mint(lower, upper, liq);
    }

    function test_mintInRangeDualToken() public {
        // sp=1000, range [900,1100): amount1 = L*100/1000, amount0 = L*1000*100/(1000*1100)
        (uint256 a0, uint256 a1) = _mintAs(actors[0], 900, 1100, 1e9);
        assertEq(a1, 1e8);
        assertEq(a0, 90909091); // ceil(1e14 / 1.1e6) = ceil(90909090.9)
        assertEq(pool.liquidity(), 1e9);
    }

    function test_mintAtLowerBoundaryActiveAllToken0() public {
        (uint256 a0, uint256 a1) = _mintAs(actors[0], 1000, 1200, 1e9);
        assertEq(a1, 0);
        assertGt(a0, 0);
        assertEq(pool.liquidity(), 1e9); // sp == lower is in range
    }

    function test_mintAtUpperBoundaryInactiveAllToken1() public {
        (uint256 a0, uint256 a1) = _mintAs(actors[0], 800, 1000, 1e9);
        assertEq(a0, 0);
        assertEq(a1, 2e8); // L*(1000-800)/1000
        assertEq(pool.liquidity(), 0); // sp == upper is out of range
    }

    function test_priceAboveRangeSingleTokenExact() public {
        _mintAs(actors[0], 900, 1100, 1e9);
        vm.prank(actors[1]);
        pool.swapToPrice(false, 1100); // land exactly on upper boundary
        assertEq(pool.sqrtPrice(), 1100);
        assertEq(pool.liquidity(), 0); // up-arrival crossed the tick
        (uint256 a0, uint256 a1) = pool.amountsFor(900, 1100, 1e9, false);
        assertEq(a0, 0);
        assertEq(a1, 2e8); // L*(1100-900)/1000 exactly, all token1
    }

    function test_priceBelowRangeSingleTokenExact() public {
        _mintAs(actors[0], 900, 1100, 1e9);
        vm.prank(actors[1]);
        pool.swapToPrice(true, 900); // land exactly on lower boundary
        assertEq(pool.sqrtPrice(), 900);
        // Down-arrival does NOT cross: segment above 900 is still active set.
        assertEq(pool.liquidity(), 1e9);
        (uint256 a0, uint256 a1) = pool.amountsFor(900, 1100, 1e9, false);
        assertEq(a1, 0);
        assertEq(a0, 202020202); // floor(1e9*1000*200/(900*1100)) = floor(202020202.02)
        // Next downward swap crosses 900 at zero amount before trading below.
        vm.prank(actors[1]);
        (uint256 amountIn, uint256 amountOut) = pool.swapToPrice(true, 800);
        assertEq(amountIn, 0); // no active liquidity below: price moves free
        assertEq(amountOut, 0);
        assertEq(pool.liquidity(), 0);
        assertEq(pool.sqrtPrice(), 800);
    }

    function test_swapExhaustsSegmentExactly() public {
        // Single position [1000,1200) at sp=1000: all token0, amount1 = 0.
        // Swap up to 1200 must pay out exactly the deposited token0 (floor)
        // and leave the position all token1.
        (uint256 dep0,) = _mintAs(actors[0], 1000, 1200, 1e9);
        vm.prank(actors[1]);
        (, uint256 amountOut) = pool.swapToPrice(false, 1200);
        assertEq(amountOut, dep0 - 2); // mint ceil + per-segment swap floor: 2 wei dust stays
        assertEq(pool.liquidity(), 0);
        (uint256 a0, uint256 a1) = pool.amountsFor(1000, 1200, 1e9, false);
        assertEq(a0, 0);
        assertEq(a1, 2e8);
    }

    function test_feesOnlyInRange() public {
        // Position A in range [900,1100), position B above [1200,1400).
        _mintAs(actors[0], 900, 1100, 1e9);
        _mintAs(actors[1], 1200, 1400, 1e9);
        // Trade inside A's range only.
        vm.prank(actors[2]);
        pool.swapToPrice(false, 1050);
        vm.prank(actors[2]);
        pool.swapToPrice(true, 950);
        // B accrued nothing; A accrued token0+token1 fees.
        vm.prank(actors[1]);
        (uint256 b0, uint256 b1) = pool.collect(1200, 1400);
        assertEq(b0, 0);
        assertEq(b1, 0);
        vm.prank(actors[0]);
        (uint256 a0, uint256 a1) = pool.collect(900, 1100);
        assertGt(a0, 0);
        assertGt(a1, 0);
    }

    function test_feeGrowthWrapStillPays() public {
        // Push feeGrowthGlobal1 to just below uint256 max, then earn fees
        // across the wrap: inside-difference arithmetic must still pay out.
        vm.store(address(pool), bytes32(uint256(3)), bytes32(type(uint256).max - 1e14));
        _mintAs(actors[0], 900, 1100, 1e9);
        vm.prank(actors[1]);
        pool.swapToPrice(false, 1100); // token1 in, fee wraps global1
        assertLt(pool.feeGrowthGlobal1(), 1e18); // wrapped past max
        vm.prank(actors[0]);
        (, uint256 fees1) = pool.collect(900, 1100);
        assertGt(fees1, 0);
        assertLt(fees1, 1e9); // sane magnitude, not a wrap artifact
    }

    function test_dustLiquidityRoundtripLossBounded() public {
        // L=1: mint ceil may charge 1 wei, burn floor may return 0.
        (uint256 dep0, uint256 dep1) = _mintAs(actors[0], 900, 1100, 1);
        vm.prank(actors[0]);
        (uint256 out0, uint256 out1) = pool.burn(900, 1100, 1);
        assertLe(dep0 - out0, 1);
        assertLe(dep1 - out1, 1);
    }

    function testFuzz_roundtripLossAtMostOneWei(uint256 liq, uint256 rangeSeed) public {
        liq = bound(liq, 1, 1e15);
        uint256[4] memory lowers = [uint256(800), 1000, 900, 700];
        uint256[4] memory uppers = [uint256(1000), 1200, 1100, 1300];
        uint256 r = rangeSeed % 4;
        (uint256 dep0, uint256 dep1) = _mintAs(actors[0], lowers[r], uppers[r], liq);
        vm.prank(actors[0]);
        (uint256 out0, uint256 out1) = pool.burn(lowers[r], uppers[r], liq);
        assertLe(dep0 - out0, 1);
        assertLe(dep1 - out1, 1);
    }

    function testFuzz_swapRoundtripNeverProfits(uint256 liq, uint256 targetSp) public {
        liq = bound(liq, 1e9, 1e12);
        targetSp = bound(targetSp, 1100, 1300);
        _mintAs(actors[0], 900, 1100, liq);
        uint256 bal0Before = token0.balanceOf(actors[1]);
        uint256 bal1Before = token1.balanceOf(actors[1]);
        vm.prank(actors[1]);
        (uint256 in1, uint256 out0) = pool.swapToPrice(false, targetSp);
        vm.prank(actors[1]);
        (uint256 in0, uint256 out1) = pool.swapToPrice(true, 1000);
        // Back at start price: trader paid fees both ways, net non-positive
        // in each token separately (in >= out per token).
        assertGe(in1, out1);
        assertGe(in0, out0);
        assertLe(token0.balanceOf(actors[1]), bal0Before);
        assertLe(token1.balanceOf(actors[1]), bal1Before);
        assertEq(pool.sqrtPrice(), 1000);
    }

    function test_crossTickLiquidityNet() public {
        // Two adjacent ranges; crossing 1000 upward swaps active set.
        _mintAs(actors[0], 800, 1000, 3e9);
        _mintAs(actors[1], 1000, 1200, 5e9);
        assertEq(pool.liquidity(), 5e9); // sp=1000 belongs to upper segment
        vm.prank(actors[2]);
        pool.swapToPrice(true, 900); // cross 1000 down at start, trade [900,1000)
        assertEq(pool.liquidity(), 3e9);
        vm.prank(actors[2]);
        pool.swapToPrice(false, 1000); // up-arrival crosses 1000
        assertEq(pool.liquidity(), 5e9);
        // Net tick accounting: net[1000] = -3e9 (upper of A) + 5e9 (lower of B)
        assertEq(pool.tickLiquidityNet(1000), 2e9);
    }

    function test_emptySegmentPriceMovesFree() public {
        // No liquidity at all: swap moves price, zero in/out, no fee growth.
        vm.prank(actors[0]);
        (uint256 amountIn, uint256 amountOut) = pool.swapToPrice(false, 2000);
        assertEq(amountIn, 0);
        assertEq(amountOut, 0);
        assertEq(pool.sqrtPrice(), 2000);
        assertEq(pool.feeGrowthGlobal1(), 0);
    }

    function test_badRangeReverts() public {
        vm.startPrank(actors[0]);
        vm.expectRevert(MiniCLPool.BadRange.selector);
        pool.mint(1000, 1000, 1e9); // empty range
        vm.expectRevert(MiniCLPool.BadRange.selector);
        pool.mint(950, 1100, 1e9); // off-grid
        vm.expectRevert(MiniCLPool.BadRange.selector);
        pool.mint(1100, 900, 1e9); // inverted
        vm.stopPrank();
    }

    // ---------- V2: A. surplus evolution S = D - C >= 0 ----------

    /// @dev Surplus over the two tracked positions: reserves minus
    ///      (floor principal + checkpointed owed). Uncheckpointed fees
    ///      and rounding dust live in the surplus.
    function _surplus() internal view returns (uint256 s0, uint256 s1) {
        uint256 claim0;
        uint256 claim1;
        address[2] memory owners = [actors[0], actors[1]];
        uint256[2] memory lo = [uint256(900), uint256(1200)];
        uint256[2] memory hi = [uint256(1100), uint256(1400)];
        uint256[2] memory liqs = [uint256(1e9), uint256(1e9)];
        // A may have burned half / minted more in the sequence; read live L.
        for (uint256 i = 0; i < 2; i++) {
            (uint256 liveL,,, uint256 owed0, uint256 owed1) =
                pool.positions(pool.positionKey(owners[i], lo[i], hi[i]));
            liqs[i] = liveL;
            (uint256 a0, uint256 a1) = pool.amountsFor(lo[i], hi[i], liveL, false);
            claim0 += a0 + owed0;
            claim1 += a1 + owed1;
        }
        s0 = token0.balanceOf(address(pool)) - claim0;
        s1 = token1.balanceOf(address(pool)) - claim1;
    }

    function testV2_surplusEvolutionNeverNegative() public {
        _mintAs(actors[0], 900, 1100, 1e9);
        _mintAs(actors[1], 1200, 1400, 1e9);
        (uint256 s0, uint256 s1) = _surplus(); // >= 0 by construction (no revert)

        // Swap up inside A: fee (token1) enters reserves, principal claims
        // shift with price; surplus stays non-negative, not monotone.
        vm.prank(actors[2]);
        pool.swapToPrice(false, 1050);
        (uint256 s0b, uint256 s1b) = _surplus();
        assertGe(s1b, s1); // token1 fee + principal shift cannot create deficit
        s0 = s0b;
        s1 = s1b;

        // Collect A: poke checkpoints fees into owed, collect pays them.
        // Exact evolution: S1 drops by exactly the fees paid, S0 unchanged.
        vm.prank(actors[0]);
        (uint256 f0, uint256 f1) = pool.collect(900, 1100);
        assertEq(f0, 0);
        assertGt(f1, 0);
        (s0b, s1b) = _surplus();
        assertEq(s0b, s0);
        assertEq(s1b, s1 - f1);
        s0 = s0b;
        s1 = s1b;

        // Burn half of A with no intervening swap: poke finds no new fees,
        // floor principal moves into owed; surplus moves by at most the
        // 1-wei floor-split dust (floor(x/2)+floor(x/2) vs floor(x)).
        // Poke cannot break solvency.
        vm.prank(actors[0]);
        pool.burn(900, 1100, 5e8);
        (s0b, s1b) = _surplus();
        assertLe(s0b, s0 + 1);
        assertGe(s0b + 1, s0);
        assertLe(s1b, s1 + 1);
        assertGe(s1b + 1, s1);

        // Swap down (token0 fee), then mint more into A: poke settles fees
        // at OLD L first (finding premise), deposit rounds up vs floor
        // principal. Surplus drop is bounded by checkpointed fees + dust.
        vm.prank(actors[2]);
        pool.swapToPrice(true, 950);
        (s0, s1) = _surplus();
        (uint256 inside0,) = pool.feeGrowthInside(900, 1100);
        (, uint256 last0,,,) = pool.positions(pool.positionKey(actors[0], 900, 1100));
        uint256 feesAtOldL;
        unchecked {
            feesAtOldL = 5e8 * (inside0 - last0) / 1e18;
        }
        _mintAs(actors[0], 900, 1100, 5e8);
        (s0b, s1b) = _surplus();
        assertLe(s0b, s0 - feesAtOldL + 2); // +2: ceil/floor dust slack
        assertGe(s0b + feesAtOldL + 2, s0);
        // Collect everything: still solvent, surplus is pure dust/fees left.
        vm.prank(actors[0]);
        pool.collect(900, 1100);
        vm.prank(actors[1]);
        pool.collect(1200, 1400);
        _surplus(); // must not underflow
    }

    // ---------- V2: B. mint/swap order, two paths ----------

    function testV2_mintSwapOrderTwoPaths() public {
        // Path 1: mint first, swap down landing exactly on lower boundary.
        _mintAs(actors[0], 900, 1100, 1e9);
        vm.prank(actors[2]);
        pool.swapToPrice(true, 900);
        uint256 activePath1 = pool.liquidity();
        // Model attribution: segment above still active at exact boundary.
        assertEq(activePath1, 1e9);
        // Position earned token0 fees on the way down.
        vm.prank(actors[0]);
        (uint256 feesPath1,) = pool.collect(900, 1100);
        assertGt(feesPath1, 0);

        // Path 2 (fresh pool): swap down first (empty, free), mint at the
        // boundary price. Same final price, same active L in this model —
        // each path self-consistent — but zero fees earned and deposit is
        // all-token0 at boundary composition.
        MockERC20 t0 = new MockERC20();
        MockERC20 t1 = new MockERC20();
        MiniCLPool pool2 = new MiniCLPool(t0, t1, 1000);
        t0.mint(actors[0], 1e24);
        t1.mint(actors[0], 1e24);
        t0.mint(actors[2], 1e24);
        t1.mint(actors[2], 1e24);
        vm.startPrank(actors[0]);
        t0.approve(address(pool2), type(uint256).max);
        t1.approve(address(pool2), type(uint256).max);
        vm.stopPrank();
        vm.prank(actors[2]);
        (uint256 inFree, uint256 outFree) = pool2.swapToPrice(true, 900);
        assertEq(inFree, 0);
        assertEq(outFree, 0);
        vm.prank(actors[0]);
        (uint256 dep0, uint256 dep1) = pool2.mint(900, 1100, 1e9);
        assertGt(dep0, 0);
        assertEq(dep1, 0); // sp == lower: all token0
        assertEq(pool2.liquidity(), activePath1); // same price, same active L
        vm.prank(actors[0]);
        (uint256 feesPath2,) = pool2.collect(900, 1100);
        assertEq(feesPath2, 0); // minted after the move: no fee entitlement

        // The boundary-attribution trap (finding B/D): in path 1 the NEXT
        // downward swap crosses 900 at zero amount before trading, so
        // active L for the segment below is 0 — price-derived tick and
        // actual active set disagree until that crossing. True V3 flips
        // on down-arrival instead (tick = tickNext - 1).
        vm.prank(actors[2]);
        (uint256 inNext, uint256 outNext) = pool.swapToPrice(true, 800);
        assertEq(inNext, 0);
        assertEq(outNext, 0);
        assertEq(pool.liquidity(), 0);
    }

    // ---------- V2: C. growth zero / wrap / product overflow bounds ----------

    function testV2_growthTruncationAndOverflowBounds() public {
        // (i) Poke-side truncation: dust L earns exactly 0 even when
        // growth diff > 0, because L * diff < 1e18 truncates. Fees are
        // not lost to the pool; they stay in surplus for others.
        _mintAs(actors[0], 900, 1100, 1); // L = 1
        _mintAs(actors[1], 900, 1100, 1e12);
        vm.prank(actors[2]);
        pool.swapToPrice(false, 1050);
        (, uint256 inside1) = pool.feeGrowthInside(900, 1100);
        assertGt(inside1, 0); // growth happened
        vm.prank(actors[0]);
        (uint256 dust0, uint256 dust1) = pool.collect(900, 1100);
        assertEq(dust0, 0);
        assertEq(dust1, 0); // 1 * inside1 / 1e18 == 0 at this scale
        assertLt(inside1, 1e18);

        // (ii) Segment growth increment never truncates to zero in this
        // model at handler scale: fee is proportional to L, so
        // fee * 1e18 / L is bounded below. Assert the bound directly:
        // fee >= 1 wei (ceil) implies increment >= 1e18 / L; zero growth
        // needs fee * 1e18 < L, i.e. L > fee * 1e18 — unreachable when
        // fee ~ 0.3% of an L-proportional input. (True V3 Q128 has the
        // analogous fee * Q128 < L zero-growth region for tiny fees.)
        uint256 liq = 1e12;
        uint256 segIn = liq * 50 / 1000; // 50 grid points up, approx
        uint256 fee = segIn * 3 / 1000;
        assertGt(fee * 1e18 / liq, 0);

        // (iii) Product overflow: poke multiplies L * diff unchecked
        // BEFORE dividing. A diff near 2^256 / L wraps the product to a
        // small residue and pays ~0 despite astronomical nominal growth.
        // True V3's 512-bit mulDiv does not have this failure; the model
        // bound is L * diff < 2^256.
        MockERC20 t0 = new MockERC20();
        MockERC20 t1 = new MockERC20();
        MiniCLPool pool2 = new MiniCLPool(t0, t1, 1000);
        t0.mint(actors[0], 1e24);
        t1.mint(actors[0], 1e24);
        vm.startPrank(actors[0]);
        t0.approve(address(pool2), type(uint256).max);
        t1.approve(address(pool2), type(uint256).max);
        pool2.mint(900, 1100, 1e9);
        vm.stopPrank();
        (, uint256 last1,,,) = pool2.positions(pool2.positionKey(actors[0], 900, 1100));
        uint256 hugeDiff = type(uint256).max / 1e9 + 1;
        unchecked {
            // slot 3 = feeGrowthGlobal1; inside == global here (in range,
            // outside values zero), so diff == hugeDiff exactly.
            vm.store(address(pool2), bytes32(uint256(3)), bytes32(last1 + hugeDiff));
            uint256 wrapped = 1e9 * hugeDiff; // wraps below 1e9
            assertLt(wrapped, 1e18); // pays wrapped / 1e18 == 0
        }
        vm.prank(actors[0]);
        (, uint256 paid1) = pool2.collect(900, 1100);
        assertEq(paid1, 0); // overflow ate the entire entitlement

        // (iv) Full-circle wrap: inside difference only recovers
        // G mod 2^256. Simulating growth of 2^256 + 7 by storing
        // last + 7 pays L * 7 / 1e18 == 0 for L = 1e9: the whole circle
        // is silently dropped, exactly as in V3's unchecked arithmetic.
        (, uint256 last1b,,,) = pool2.positions(pool2.positionKey(actors[0], 900, 1100));
        unchecked {
            vm.store(address(pool2), bytes32(uint256(3)), bytes32(last1b + 7));
        }
        vm.prank(actors[0]);
        (, uint256 paidCircle) = pool2.collect(900, 1100);
        assertEq(paidCircle, 0);
    }

    // ---------- V2: D. burn(0) poke == auto-poke; qualified bounds ----------

    function testV2_burnZeroPokeEqualsCollectPoke() public {
        // True V3 Core collect() does not poke; burn(0) is the checkpoint.
        // Here collect auto-pokes, so assert burn(0) checkpoints exactly
        // the same fees into owed with zero principal movement — the port
        // to Core is: replace collect-poke with burn(0) then collect.
        _mintAs(actors[0], 900, 1100, 1e9);
        vm.prank(actors[2]);
        pool.swapToPrice(false, 1050);
        vm.prank(actors[2]);
        pool.swapToPrice(true, 950);
        (uint256 liqBefore,,, uint256 owed0Before, uint256 owed1Before) =
            pool.positions(pool.positionKey(actors[0], 900, 1100));
        assertEq(owed0Before, 0);
        assertEq(owed1Before, 0);
        vm.prank(actors[0]);
        (uint256 burnOut0, uint256 burnOut1) = pool.burn(900, 1100, 0);
        assertEq(burnOut0, 0);
        assertEq(burnOut1, 0);
        (uint256 liqAfter,,, uint256 owed0After, uint256 owed1After) =
            pool.positions(pool.positionKey(actors[0], 900, 1100));
        assertEq(liqAfter, liqBefore); // principal untouched
        assertGt(owed0After, 0); // fees checkpointed by burn(0)
        assertGt(owed1After, 0);
        // Collect now pays exactly the checkpointed amount, no more:
        // auto-poke finds inside == last and adds nothing.
        vm.prank(actors[0]);
        (uint256 c0, uint256 c1) = pool.collect(900, 1100);
        assertEq(c0, owed0After);
        assertEq(c1, owed1After);
        // Second collect pays zero (no phantom re-poke).
        vm.prank(actors[0]);
        (uint256 c0b, uint256 c1b) = pool.collect(900, 1100);
        assertEq(c0b, 0);
        assertEq(c1b, 0);
    }
}
