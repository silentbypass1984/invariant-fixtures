// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

/// @title AmmInvariantV2 — constant-product AMM core state-machine invariants
/// @notice V2 after adversarial review: potential-function invariant Phi=xy/S^2,
/// TWAP deviation bound with dt = total seconds the deviating cached price
/// actually accumulated, first-deposit share fraction f=(S-1000)/S.
/// @dev k-monotonicity is NOT a no-profit proof: k can grow while a closed
/// single-actor loop still needs the potential function to rule out profit.
/// No-profit closure: Phi=xy/S^2 is non-decreasing under every successful
/// mint/burn/swap/sync/skim/donate transition, so a closed loop returning
/// reserves and supply to start cannot extract net assets (any extraction
/// would strictly decrease Phi). k alone does not compose this way because
/// burn legitimately lowers k while Phi is preserved.
/// @notice Single-file fixture: MockERC20 + minimal x*y=k pair (0.3% fee,
/// LP mint/burn, sync/skim, UQ112x112 TWAP cumulative prices) injected in
/// the same file. No external imports beyond forge-std.
/// @dev Quantifier discipline (learned the hard way): every assertion states
/// whether it is single-step, bounded-sequence, or arbitrary-sequence.
/// k-monotonicity is asserted per-swap (burn legitimately lowers k), never
/// as an arbitrary-sequence invariant.

contract MockERC20 {
    string public name;
    uint8 public decimals = 18;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(string memory name_) {
        name = name_;
    }

    function mint(address to, uint256 amount) external {
        totalSupply += amount;
        balanceOf[to] += amount;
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

/// @notice Minimal Uniswap-v2-style pair. Reserves are uint256 here (v2 packs
/// uint112); cumulative prices use the same UQ112x112 encoding and the same
/// "accumulate old price over elapsed time before updating reserves" order.
contract AmmPair {
    uint256 public constant MINIMUM_LIQUIDITY = 1000;
    uint256 internal constant Q112 = 2 ** 112;

    MockERC20 public token0;
    MockERC20 public token1;

    uint256 public reserve0;
    uint256 public reserve1;
    uint32 public blockTimestampLast;
    uint256 public price0CumulativeLast;
    uint256 public price1CumulativeLast;

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(MockERC20 token0_, MockERC20 token1_) {
        token0 = token0_;
        token1 = token1_;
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

    function _mintLp(address to, uint256 amount) internal {
        totalSupply += amount;
        balanceOf[to] += amount;
    }

    function _burnLp(address from, uint256 amount) internal {
        balanceOf[from] -= amount;
        totalSupply -= amount;
    }

    function _update(uint256 bal0, uint256 bal1) internal {
        uint32 ts = uint32(block.timestamp);
        uint32 elapsed = ts - blockTimestampLast;
        if (elapsed > 0 && reserve0 > 0 && reserve1 > 0) {
            // Accumulate the OLD price over the elapsed window first.
            price0CumulativeLast += ((reserve1 * Q112) / reserve0) * elapsed;
            price1CumulativeLast += ((reserve0 * Q112) / reserve1) * elapsed;
        }
        reserve0 = bal0;
        reserve1 = bal1;
        blockTimestampLast = ts;
    }

    function mint(address to) external returns (uint256 liquidity) {
        uint256 bal0 = token0.balanceOf(address(this));
        uint256 bal1 = token1.balanceOf(address(this));
        uint256 amount0 = bal0 - reserve0;
        uint256 amount1 = bal1 - reserve1;
        if (totalSupply == 0) {
            liquidity = _sqrt(amount0 * amount1) - MINIMUM_LIQUIDITY;
            _mintLp(address(0), MINIMUM_LIQUIDITY);
        } else {
            uint256 liq0 = (amount0 * totalSupply) / reserve0;
            uint256 liq1 = (amount1 * totalSupply) / reserve1;
            liquidity = liq0 < liq1 ? liq0 : liq1;
        }
        require(liquidity > 0, "INSUFFICIENT_LIQUIDITY_MINTED");
        _mintLp(to, liquidity);
        _update(bal0, bal1);
    }

    function burn(address to) external returns (uint256 amount0, uint256 amount1) {
        uint256 bal0 = token0.balanceOf(address(this));
        uint256 bal1 = token1.balanceOf(address(this));
        uint256 liquidity = balanceOf[address(this)];
        amount0 = (liquidity * bal0) / totalSupply;
        amount1 = (liquidity * bal1) / totalSupply;
        require(amount0 > 0 && amount1 > 0, "INSUFFICIENT_LIQUIDITY_BURNED");
        _burnLp(address(this), liquidity);
        token0.transfer(to, amount0);
        token1.transfer(to, amount1);
        _update(token0.balanceOf(address(this)), token1.balanceOf(address(this)));
    }

    function swap(uint256 amount0Out, uint256 amount1Out, address to) external {
        require(amount0Out > 0 || amount1Out > 0, "INSUFFICIENT_OUTPUT");
        require(amount0Out < reserve0 && amount1Out < reserve1, "INSUFFICIENT_LIQUIDITY");
        if (amount0Out > 0) token0.transfer(to, amount0Out);
        if (amount1Out > 0) token1.transfer(to, amount1Out);
        uint256 bal0 = token0.balanceOf(address(this));
        uint256 bal1 = token1.balanceOf(address(this));
        uint256 amount0In = bal0 > reserve0 - amount0Out ? bal0 - (reserve0 - amount0Out) : 0;
        uint256 amount1In = bal1 > reserve1 - amount1Out ? bal1 - (reserve1 - amount1Out) : 0;
        require(amount0In > 0 || amount1In > 0, "INSUFFICIENT_INPUT");
        uint256 bal0Adj = bal0 * 1000 - amount0In * 3;
        uint256 bal1Adj = bal1 * 1000 - amount1In * 3;
        require(bal0Adj * bal1Adj >= reserve0 * reserve1 * 1000 ** 2, "K");
        _update(bal0, bal1);
    }

    function skim(address to) external {
        token0.transfer(to, token0.balanceOf(address(this)) - reserve0);
        token1.transfer(to, token1.balanceOf(address(this)) - reserve1);
    }

    function sync() external {
        _update(token0.balanceOf(address(this)), token1.balanceOf(address(this)));
    }

    function _sqrt(uint256 y) internal pure returns (uint256 z) {
        if (y > 3) {
            z = y;
            uint256 x = y / 2 + 1;
            while (x < z) {
                z = x;
                x = (y / x + x) / 2;
            }
        } else if (y != 0) {
            z = 1;
        }
    }
}

/// @notice Handler: bounded realistic actions, ghost violation flags for
/// per-step properties that are NOT arbitrary-sequence invariants.
contract AmmHandler is Test {
    AmmPair public pair;
    MockERC20 public token0;
    MockERC20 public token1;
    address public alice = address(0xA11CE);
    address public bob = address(0xB0B);

    // Ghost violation counters; invariants assert these stay zero.
    uint256 public ghostKDecreasedOnSwap;
    uint256 public ghostTwapDecreased;
    uint256 public ghostSkimMismatch;
    uint256 public ghostSwapCount;
    uint256 public ghostPhiDecreased;
    // Ghost initial potential Phi0 = x0*y0/S0^2, stored as numerator factors
    // for cross-multiplied comparison (no floor division anywhere).
    uint256 public ghostPhiX0;
    uint256 public ghostPhiY0;
    uint256 public ghostPhiS0;
    uint256 public ghostMintCount;
    uint256 public ghostBurnCount;

    uint256 internal _prevCum0;
    uint256 internal _prevCum1;

    constructor(AmmPair pair_, MockERC20 token0_, MockERC20 token1_) {
        pair = pair_;
        token0 = token0_;
        token1 = token1_;
        _prevCum0 = pair.price0CumulativeLast();
        _prevCum1 = pair.price1CumulativeLast();
        ghostPhiX0 = pair.reserve0();
        ghostPhiY0 = pair.reserve1();
        ghostPhiS0 = pair.totalSupply();
    }

    /// Phi = x*y/S^2 non-decreasing vs initial, cross-multiplied:
    /// x*y*S0^2 >= x0*y0*S^2. Overflow bound: handler caps per-call inflow
    /// at 1e17 and depth is 64, so reserves <= ~1.3e19 and supply stays
    /// <= ~1e21 in every reachable state here; worst product
    /// 1.3e19*1.3e19*(1e15)^2 ~ 1.7e68 and 1e30*(1e21)^2 = 1e72, both
    /// far below 2^256 ~ 1.16e77. If bounds are raised, re-derive this.
    function phiNonDecreasing() public view returns (bool) {
        uint256 x = pair.reserve0();
        uint256 y = pair.reserve1();
        uint256 supply = pair.totalSupply();
        if (supply == 0) return true;
        return x * y * ghostPhiS0 * ghostPhiS0 >= ghostPhiX0 * ghostPhiY0 * supply * supply;
    }

    function _checkPhi() internal {
        if (!phiNonDecreasing()) ghostPhiDecreased++;
    }

    function _checkTwap() internal {
        uint256 c0 = pair.price0CumulativeLast();
        uint256 c1 = pair.price1CumulativeLast();
        if (c0 < _prevCum0 || c1 < _prevCum1) ghostTwapDecreased++;
        _prevCum0 = c0;
        _prevCum1 = c1;
    }

    function _actor(uint256 seed) internal view returns (address) {
        return seed % 2 == 0 ? alice : bob;
    }

    function addLiquidity(uint256 seed, uint256 amount0, uint256 amount1) external {
        address actor = _actor(seed);
        amount0 = bound(amount0, 1e12, 1e17);
        amount1 = bound(amount1, 1e12, 1e17);
        vm.startPrank(actor);
        token0.transfer(address(pair), amount0);
        token1.transfer(address(pair), amount1);
        try pair.mint(actor) {
            ghostMintCount++;
        } catch {}
        vm.stopPrank();
        _checkTwap();
        _checkPhi();
    }

    function removeLiquidity(uint256 seed, uint256 fractionBps) external {
        address actor = _actor(seed);
        uint256 bal = pair.balanceOf(actor);
        if (bal == 0) return;
        fractionBps = bound(fractionBps, 1, 10000);
        uint256 liq = (bal * fractionBps) / 10000;
        if (liq == 0) liq = 1;
        vm.startPrank(actor);
        pair.transfer(address(pair), liq);
        try pair.burn(actor) {
            ghostBurnCount++;
        } catch {
            // Burn can revert on dust (amount rounds to 0); LP stays in pair
            // and is counted by the sum invariant. Not a violation.
        }
        vm.stopPrank();
        _checkTwap();
        _checkPhi();
    }

    function swap0For1(uint256 seed, uint256 amountIn) external {
        _swap(seed, amountIn, true);
    }

    function swap1For0(uint256 seed, uint256 amountIn) external {
        _swap(seed, amountIn, false);
    }

    function _swap(uint256 seed, uint256 amountIn, bool zeroForOne) internal {
        address actor = _actor(seed);
        uint256 rIn = zeroForOne ? pair.reserve0() : pair.reserve1();
        uint256 rOut = zeroForOne ? pair.reserve1() : pair.reserve0();
        if (rIn == 0 || rOut == 0) return;
        amountIn = bound(amountIn, 1e10, rIn / 2 + 1);
        uint256 amountOut = (amountIn * 997 * rOut) / (rIn * 1000 + amountIn * 997);
        if (amountOut == 0 || amountOut >= rOut) return;
        uint256 kBefore = pair.reserve0() * pair.reserve1();
        vm.startPrank(actor);
        if (zeroForOne) {
            token0.transfer(address(pair), amountIn);
            pair.swap(0, amountOut, actor);
        } else {
            token1.transfer(address(pair), amountIn);
            pair.swap(amountOut, 0, actor);
        }
        vm.stopPrank();
        ghostSwapCount++;
        // Per-swap k monotonicity: fee retention + floor rounding can only
        // grow the reserve product. (Burn/sync are different transitions.)
        if (pair.reserve0() * pair.reserve1() < kBefore) ghostKDecreasedOnSwap++;
        _checkTwap();
        _checkPhi();
    }

    function donate(uint256 seed, uint256 amount) external {
        address actor = _actor(seed);
        amount = bound(amount, 1, 1e17);
        vm.prank(actor);
        if (seed % 2 == 0) token0.transfer(address(pair), amount);
        else token1.transfer(address(pair), amount);
        _checkTwap();
        _checkPhi();
    }

    function skim(uint256 seed) external {
        address actor = _actor(seed);
        uint256 excess0 = token0.balanceOf(address(pair)) - pair.reserve0();
        uint256 excess1 = token1.balanceOf(address(pair)) - pair.reserve1();
        uint256 before0 = token0.balanceOf(actor);
        uint256 before1 = token1.balanceOf(actor);
        pair.skim(actor);
        // Skim pays exactly the donation excess, reserves untouched.
        if (token0.balanceOf(actor) - before0 != excess0) ghostSkimMismatch++;
        if (token1.balanceOf(actor) - before1 != excess1) ghostSkimMismatch++;
        if (token0.balanceOf(address(pair)) != pair.reserve0()) ghostSkimMismatch++;
        if (token1.balanceOf(address(pair)) != pair.reserve1()) ghostSkimMismatch++;
        _checkTwap();
        _checkPhi();
    }

    function sync() external {
        pair.sync();
        _checkTwap();
        _checkPhi();
    }

    function warp(uint256 secs) external {
        secs = bound(secs, 1, 3600);
        vm.warp(block.timestamp + secs);
        pair.sync();
        _checkTwap();
        _checkPhi();
    }
}

contract AmmInvariantTest is StdInvariant, Test {
    MockERC20 internal token0;
    MockERC20 internal token1;
    AmmPair internal pair;
    AmmHandler internal handler;
    address internal alice = address(0xA11CE);
    address internal bob = address(0xB0B);
    uint256 internal constant SEED = 1e15;

    function setUp() public {
        token0 = new MockERC20("Token0");
        token1 = new MockERC20("Token1");
        pair = new AmmPair(token0, token1);
        token0.mint(alice, 1e24);
        token1.mint(alice, 1e24);
        token0.mint(bob, 1e24);
        token1.mint(bob, 1e24);
        vm.startPrank(alice);
        token0.transfer(address(pair), SEED);
        token1.transfer(address(pair), SEED);
        pair.mint(alice);
        vm.stopPrank();

        handler = new AmmHandler(pair, token0, token1);
        bytes4[] memory selectors = new bytes4[](8);
        selectors[0] = AmmHandler.addLiquidity.selector;
        selectors[1] = AmmHandler.removeLiquidity.selector;
        selectors[2] = AmmHandler.swap0For1.selector;
        selectors[3] = AmmHandler.swap1For0.selector;
        selectors[4] = AmmHandler.donate.selector;
        selectors[5] = AmmHandler.skim.selector;
        selectors[6] = AmmHandler.sync.selector;
        selectors[7] = AmmHandler.warp.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
        targetContract(address(handler));
    }

    // ---- Arbitrary-sequence invariants ----

    /// LP shares are conserved across every holder incl. locked minimum and
    /// LP sitting in the pair awaiting burn.
    function invariant_lpSharesConserved() public view {
        uint256 sum =
            pair.balanceOf(alice) + pair.balanceOf(bob) + pair.balanceOf(address(pair)) + pair.balanceOf(address(0));
        assertEq(sum, pair.totalSupply());
    }

    /// Sum of every holder's floor redemption claim never exceeds reserves.
    function invariant_redemptionClaimsWithinReserves() public view {
        uint256 supply = pair.totalSupply();
        if (supply == 0) return;
        address[4] memory holders = [alice, bob, address(pair), address(0)];
        uint256 claim0;
        uint256 claim1;
        for (uint256 i = 0; i < 4; i++) {
            uint256 liq = pair.balanceOf(holders[i]);
            claim0 += (liq * pair.reserve0()) / supply;
            claim1 += (liq * pair.reserve1()) / supply;
        }
        assertLe(claim0, pair.reserve0());
        assertLe(claim1, pair.reserve1());
    }

    /// Reserves never exceed actual balances; the gap is exactly unskimmed
    /// donations (skim exactness is ghost-checked per call).
    function invariant_reservesWithinBalances() public view {
        assertLe(pair.reserve0(), token0.balanceOf(address(pair)));
        assertLe(pair.reserve1(), token1.balanceOf(address(pair)));
    }

    /// Per-step properties recorded by the handler: k never decreases on a
    /// swap, TWAP cumulative never decreases, skim pays exactly the excess.
    function invariant_noGhostViolations() public view {
        assertEq(handler.ghostKDecreasedOnSwap(), 0);
        assertEq(handler.ghostTwapDecreased(), 0);
        assertEq(handler.ghostSkimMismatch(), 0);
        assertEq(handler.ghostPhiDecreased(), 0);
    }

    /// Potential function Phi = x*y/S^2 never decreases over ANY successful
    /// sequence (arbitrary-sequence invariant, cross-multiplied, no floor).
    /// This, not k-monotonicity, is the composable no-profit closure.
    function invariant_potentialNonDecreasing() public view {
        assertTrue(handler.phiNonDecreasing());
    }

    // ---- Single-step / bounded-sequence properties ----

    /// A fee swap strictly grows k when the trade is non-dust.
    function test_swapStrictlyGrowsK() public {
        uint256 kBefore = pair.reserve0() * pair.reserve1();
        uint256 amountIn = 1e14;
        uint256 amountOut = (amountIn * 997 * pair.reserve1()) / (pair.reserve0() * 1000 + amountIn * 997);
        vm.startPrank(alice);
        token0.transfer(address(pair), amountIn);
        pair.swap(0, amountOut, alice);
        vm.stopPrank();
        assertGt(pair.reserve0() * pair.reserve1(), kBefore);
    }

    /// Round trip x -> y -> x' loses at most the two fees plus price impact;
    /// for x <= reserve/10 the total loss is under 1% + 2 wei, and x' <= x
    /// always (no sequence of one round trip creates assets).
    function testFuzz_swapRoundTripLossBound(uint256 x) public {
        x = bound(x, 1e12, SEED / 10);
        uint256 r0 = pair.reserve0();
        uint256 r1 = pair.reserve1();
        uint256 y = (x * 997 * r1) / (r0 * 1000 + x * 997);
        vm.startPrank(alice);
        token0.transfer(address(pair), x);
        pair.swap(0, y, alice);
        uint256 r0b = pair.reserve0();
        uint256 r1b = pair.reserve1();
        uint256 xBack = (y * 997 * r0b) / (r1b * 1000 + y * 997);
        token1.transfer(address(pair), y);
        pair.swap(xBack, 0, alice);
        vm.stopPrank();
        assertLe(xBack, x);
        assertGe(xBack + x / 100 + 2, x);
    }

    /// TWAP exactness: cumulative delta over a window equals old price times
    /// elapsed, segment by segment. A same-block manipulation swap moves the
    /// spot price but adds exactly zero to the cumulative (elapsed = 0);
    /// holding the manipulated price for dt seconds contributes exactly
    /// pManipulated * dt, so TWAP deviation over T+dt is weighted dt/(T+dt).
    function testFuzz_twapSegmentExactness(uint256 t, uint256 dt) public {
        t = bound(t, 10, 10000);
        dt = bound(dt, 1, 10000);
        uint256 cumStart = pair.price0CumulativeLast();
        uint256 price0 = (pair.reserve1() * 2 ** 112) / pair.reserve0();
        vm.warp(block.timestamp + t);
        pair.sync();
        assertEq(pair.price0CumulativeLast() - cumStart, price0 * t);

        uint256 cumBeforeSwap = pair.price0CumulativeLast();
        uint256 amountIn = 5e14;
        uint256 amountOut = (amountIn * 997 * pair.reserve1()) / (pair.reserve0() * 1000 + amountIn * 997);
        vm.startPrank(alice);
        token0.transfer(address(pair), amountIn);
        pair.swap(0, amountOut, alice);
        vm.stopPrank();
        // Single-block manipulation: cumulative untouched in the same block.
        assertEq(pair.price0CumulativeLast(), cumBeforeSwap);

        uint256 priceManipulated = (pair.reserve1() * 2 ** 112) / pair.reserve0();
        vm.warp(block.timestamp + dt);
        pair.sync();
        assertEq(pair.price0CumulativeLast() - cumBeforeSwap, priceManipulated * dt);
    }

    /// Donation + sync socializes the donation to LPs (claim per share
    /// rises); donation + skim pays the skimmer exactly, LPs get nothing.
    function test_donateSyncVsSkim() public {
        uint256 aliceLiq = pair.balanceOf(alice);
        uint256 claimBefore = (aliceLiq * pair.reserve0()) / pair.totalSupply();
        vm.prank(bob);
        token0.transfer(address(pair), 1e14);
        pair.sync();
        uint256 claimAfterSync = (aliceLiq * pair.reserve0()) / pair.totalSupply();
        assertGt(claimAfterSync, claimBefore);

        uint256 bobBefore = token0.balanceOf(bob);
        vm.prank(alice);
        token0.transfer(address(pair), 1e14);
        pair.skim(bob);
        assertEq(token0.balanceOf(bob) - bobBefore, 1e14);
        assertEq(token0.balanceOf(address(pair)), pair.reserve0());
    }

    /// First-deposit LP inflation (ERC4626-isomorphic): attacker seeds
    /// 1001/1001 for 1 LP share, donates 1e18, victim's equal deposit mints
    /// ~0 shares — but MINIMUM_LIQUIDITY locked at address(0) holds
    /// 1000/1001 of the pool, so the attacker recovers ~1/1001 and nets a
    /// large loss. The lock, not the formula, is the defense.
    function test_firstDepositInflationAttackerLoses() public {
        MockERC20 t0 = new MockERC20("T0");
        MockERC20 t1 = new MockERC20("T1");
        AmmPair p = new AmmPair(t0, t1);
        address attacker = address(0xBAD);
        address victim = address(0x71C);
        t0.mint(attacker, 2e18);
        t1.mint(attacker, 2e18);
        t0.mint(victim, 1e18);
        t1.mint(victim, 1e18);

        vm.startPrank(attacker);
        t0.transfer(address(p), 1001);
        t1.transfer(address(p), 1001);
        uint256 attackerLiq = p.mint(attacker);
        assertEq(attackerLiq, 1);
        t0.transfer(address(p), 1e18);
        t1.transfer(address(p), 1e18);
        p.sync();
        vm.stopPrank();

        vm.startPrank(victim);
        t0.transfer(address(p), 1e17);
        t1.transfer(address(p), 1e17);
        uint256 victimLiq = p.mint(victim);
        vm.stopPrank();
        // Victim shares are dust relative to deposit: inflation bites victim.
        assertLt(victimLiq, 1000);

        uint256 attackerBefore = t0.balanceOf(attacker);
        vm.startPrank(attacker);
        p.transfer(address(p), attackerLiq);
        (uint256 out0,) = p.burn(attacker);
        vm.stopPrank();
        // Attacker spent 1e18 + 1001, recovers ~1/1001 of the pool.
        assertLt(t0.balanceOf(attacker) - attackerBefore, 1e16);
        assertLt(out0, 1e16);
    }

    // ---- V2: TWAP deviation bound, dt = deviating cached-price seconds ----

    /// Bound: |TWAP - p*| <= maxDev * dt / (T + dt), where dt is the TOTAL
    /// seconds the deviating cached price actually accumulated (sum over
    /// segments), T the honest-price seconds, maxDev the largest segment
    /// deviation. Time share alone is not an absolute bound without maxDev.
    /// Manipulated prices only accumulate from the sync/swap timestamp that
    /// caches them; intra-block manipulation restored in-block adds 0 dt.
    function testFuzz_twapDeviationBoundMultiBlock(uint256 t, uint256 d1, uint256 d2, uint256 d3) public {
        t = bound(t, 100, 10000);
        d1 = bound(d1, 1, 5000);
        d2 = bound(d2, 1, 5000);
        d3 = bound(d3, 1, 5000);
        uint256 q = 2 ** 112;
        uint256 pStar = (pair.reserve1() * q) / pair.reserve0(); // = Q112
        uint256 cumStart = pair.price0CumulativeLast();

        // Honest segment T at p*.
        vm.warp(block.timestamp + t);
        pair.sync();

        uint256 maxDev = 0;
        uint256[3] memory dts = [d1, d2, d3];
        uint256[3] memory ins = [uint256(5e14), 3e14, 2e14];
        for (uint256 i = 0; i < 3; i++) {
            // Manipulate (cached at this timestamp), hold for dts[i].
            uint256 amountOut = (ins[i] * 997 * pair.reserve1()) / (pair.reserve0() * 1000 + ins[i] * 997);
            vm.startPrank(alice);
            token0.transfer(address(pair), ins[i]);
            pair.swap(0, amountOut, alice);
            vm.stopPrank();
            uint256 pI = (pair.reserve1() * q) / pair.reserve0();
            uint256 dev = pI > pStar ? pI - pStar : pStar - pI;
            if (dev > maxDev) maxDev = dev;
            vm.warp(block.timestamp + dts[i]);
            pair.sync();
        }
        uint256 dt = d1 + d2 + d3;
        uint256 twap = (pair.price0CumulativeLast() - cumStart) / (t + dt);
        uint256 twapDev = twap > pStar ? twap - pStar : pStar - twap;
        // Cross-multiplied bound; slack (t+dt) covers TWAP floor division.
        assertLe(twapDev * (t + dt), maxDev * dt + (t + dt));
        // And the bound is not vacuous: deviation actually occurred.
        assertGt(maxDev, 0);
        assertGt(twapDev, 0);
    }

    /// Intra-block manipulation restored in the same block contributes
    /// exactly zero dt: cumulative only moves on elapsed cached price.
    function test_twapIntraBlockManipulationZeroDt() public {
        vm.warp(block.timestamp + 100);
        pair.sync();
        uint256 cum = pair.price0CumulativeLast();
        for (uint256 i = 0; i < 5; i++) {
            uint256 amountIn = 4e14;
            uint256 amountOut = (amountIn * 997 * pair.reserve1()) / (pair.reserve0() * 1000 + amountIn * 997);
            vm.startPrank(alice);
            token0.transfer(address(pair), amountIn);
            pair.swap(0, amountOut, alice);
            // Swap back in the same block.
            uint256 backIn = amountOut;
            uint256 backOut = (backIn * 997 * pair.reserve0()) / (pair.reserve1() * 1000 + backIn * 997);
            token1.transfer(address(pair), backIn);
            pair.swap(backOut, 0, alice);
            vm.stopPrank();
            assertEq(pair.price0CumulativeLast(), cum);
        }
    }

    // ---- V2: first-deposit share fraction f = (S-1000)/S ----

    function _freshPairWith(uint256 a, uint256 b)
        internal
        returns (AmmPair p, MockERC20 t0, MockERC20 t1, uint256 liq)
    {
        t0 = new MockERC20("T0");
        t1 = new MockERC20("T1");
        p = new AmmPair(t0, t1);
        address dep = address(0xDE9);
        t0.mint(dep, a);
        t1.mint(dep, b);
        vm.startPrank(dep);
        t0.transfer(address(p), a);
        t1.transfer(address(p), b);
        liq = p.mint(dep);
        vm.stopPrank();
    }

    function _sqrtRef(uint256 y) internal pure returns (uint256 z) {
        if (y > 3) {
            z = y;
            uint256 x = y / 2 + 1;
            while (x < z) {
                z = x;
                x = (y / x + x) / 2;
            }
        } else if (y != 0) {
            z = 1;
        }
    }

    /// General form: S = floor(sqrt(a*b)), depositor shares = S - 1000,
    /// share fraction f = (S-1000)/S. 1/1001 locked is only the S=1001 case.
    /// Extreme asymmetry (1 wei vs 1e18) included via bounds.
    function testFuzz_firstDepositShareFraction(uint256 a, uint256 b) public {
        a = bound(a, 1, 1e18);
        b = bound(b, 1, 1e18);
        uint256 s = _sqrtRef(a * b);
        if (s <= 1000) return; // mint would revert; boundary covered below
        (AmmPair p,,, uint256 liq) = _freshPairWith(a, b);
        assertEq(p.totalSupply(), s);
        assertEq(liq, s - 1000);
        assertEq(p.balanceOf(address(0)), 1000);
        // f = (S-1000)/S exactly, cross-multiplied.
        assertEq(liq * s, (s - 1000) * s);
        assertEq((liq + 1000), s);
    }

    /// Shares depend only on the geometric mean: (a*k, b) and (a, b*k)
    /// mint identical liquidity despite opposite asymmetry.
    function testFuzz_firstDepositGeometricMeanOnly(uint256 a0, uint256 b0, uint256 k) public {
        a0 = bound(a0, 1e4, 1e12);
        b0 = bound(b0, 1e4, 1e12);
        k = bound(k, 1, 1e6);
        (,,, uint256 liq1) = _freshPairWith(a0 * k, b0);
        (,,, uint256 liq2) = _freshPairWith(a0, b0 * k);
        assertEq(liq1, liq2);
        assertEq(liq1, _sqrtRef(a0 * b0 * k) - 1000);
    }

    /// Share fraction != asset recovery rate: burn floors both sides, so
    /// recovery on the small side lags f; at 1 wei / 1e18 the small-side
    /// redemption floors to 0 and burn reverts outright.
    function test_firstDepositRecoveryNotShareFraction() public {
        // a=1e4, b=1e18: S=1e11, f = 1 - 1e-8, but small-side recovery
        // floor(liq*a/S) = 9999 of 10000 (99.99%), measurably below f.
        (AmmPair p, MockERC20 t0,, uint256 liq) = _freshPairWith(1e4, 1e18);
        address dep = address(0xDE9);
        vm.startPrank(dep);
        p.transfer(address(p), liq);
        (uint256 out0, uint256 out1) = p.burn(dep);
        vm.stopPrank();
        assertEq(out0, 9999);
        assertLt(out0 * p.totalSupply(), liq * 1e4 + p.totalSupply()); // floor gap exists
        assertGt(out1, 0);
        assertEq(t0.balanceOf(dep), 9999);

        // Extreme: 1 wei / 1e18, S=1e9, liq=1e9-1000, small side floors to 0.
        (AmmPair p2,,, uint256 liq2) = _freshPairWith(1, 1e18);
        assertEq(liq2, 1e9 - 1000);
        vm.startPrank(dep);
        p2.transfer(address(p2), liq2);
        vm.expectRevert(bytes("INSUFFICIENT_LIQUIDITY_BURNED"));
        p2.burn(dep);
        vm.stopPrank();
    }
}
