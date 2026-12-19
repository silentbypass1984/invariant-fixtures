// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Test} from "forge-std/Test.sol";

/// @title ERC4626 first-depositor inflation (donation) attack — regression + invariant suite, V2
/// @notice V2 changes (each pinned by a test below):
///         1. QUANTIFIER FIX. V1 claimed "the attacker can never profit" from a
///            SINGLE-victim fuzz. That is false for sequences: repeated
///            zero-share deposits keep satisfying the zero-mint condition
///            (A grows, S does not), and once cumulative zero-mint deposits
///            U >= D + 2 (D = donation) the attacker redeems more than he
///            put in, at ANY offset. Reproduced in
///            test_multiVictimZeroMint_offset0_attackerProfits. The true
///            statements are: single victim => profit <= 0, and in general
///            profit > 0 iff U >= D + 2 (exact, sharp).
///         2. Exact zero-share threshold u_min = ceil((A+1)/(S+10**offset)):
///            convertToShares(u) > 0 iff u >= u_min, fuzzed at arbitrary
///            states, replacing V1's loose donation/100000 bound (~20x slack).
///         3. Solvency invariant tightened: total claims <= totalAssets
///            exactly, no +1 wei slack.
/// @notice Self-contained: the mock asset and a minimal ERC4626 vault implementing
///         OpenZeppelin's virtual shares / virtual assets offset defense
///         (`convertToShares = assets * (totalSupply + 10**offset) / (totalAssets + 1)`)
///         are injected in this file. The only import is forge-std.
/// @dev Honest boundaries of this fixture:
///      - Plain multiplication instead of OZ Math.mulDiv (512-bit). Amounts are
///        bounded in every handler/fuzz entry point so products stay << 2**256;
///        production OZ code handles the full uint256 range.
///      - No maxDeposit/maxMint/maxWithdraw/maxRedeem, no permit, no hooks.
///        The tested surface is deposit/mint/withdraw/redeem + conversions.
///      - totalAssets() is the raw token balance, i.e. donation-sensitive,
///        exactly like the OZ default implementation.

/// ---------------------------------------------------------------------------
/// Mock asset token
/// ---------------------------------------------------------------------------
contract MockERC20V2 {
    string public name = "Mock Asset";
    string public symbol = "MOCK";
    uint8 public decimals = 18;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    function mint(address to, uint256 amount) external {
        totalSupply += amount;
        balanceOf[to] += amount;
        emit Transfer(address(0), to, amount);
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        _transfer(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) {
            require(allowed >= amount, "allowance");
            allowance[from][msg.sender] = allowed - amount;
        }
        _transfer(from, to, amount);
        return true;
    }

    function _transfer(address from, address to, uint256 amount) internal {
        require(balanceOf[from] >= amount, "balance");
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
    }
}

/// ---------------------------------------------------------------------------
/// Minimal ERC4626 vault with OpenZeppelin virtual-offset defense
/// ---------------------------------------------------------------------------
contract Vault4626V2 {
    MockERC20V2 public immutable asset;
    uint8 public immutable decimalsOffset;

    uint256 public totalSupply; // shares
    mapping(address => uint256) public balanceOf; // shares
    mapping(address => mapping(address => uint256)) public allowance; // shares

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(
        address indexed sender, address indexed receiver, address indexed owner, uint256 assets, uint256 shares
    );

    constructor(MockERC20V2 asset_, uint8 decimalsOffset_) {
        asset = asset_;
        decimalsOffset = decimalsOffset_;
    }

    function decimals() public view returns (uint8) {
        return asset.decimals() + decimalsOffset;
    }

    /// @dev Donation-sensitive by design: direct transfers inflate the price.
    function totalAssets() public view returns (uint256) {
        return asset.balanceOf(address(this));
    }

    function _virtualShares() internal view returns (uint256) {
        return 10 ** uint256(decimalsOffset);
    }

    /// @dev OZ formula: assets * (totalSupply + 10**offset) / (totalAssets + 1), floor.
    function convertToShares(uint256 assets) public view returns (uint256) {
        return (assets * (totalSupply + _virtualShares())) / (totalAssets() + 1);
    }

    /// @dev OZ formula: shares * (totalAssets + 1) / (totalSupply + 10**offset), floor.
    function convertToAssets(uint256 shares) public view returns (uint256) {
        return (shares * (totalAssets() + 1)) / (totalSupply + _virtualShares());
    }

    function previewDeposit(uint256 assets) public view returns (uint256) {
        return convertToShares(assets);
    }

    function previewRedeem(uint256 shares) public view returns (uint256) {
        return convertToAssets(shares);
    }

    /// @dev Ceil rounding, as in OZ previewMint.
    function previewMint(uint256 shares) public view returns (uint256) {
        uint256 numerator = shares * (totalAssets() + 1);
        uint256 denominator = totalSupply + _virtualShares();
        return (numerator + denominator - 1) / denominator;
    }

    /// @dev Ceil rounding, as in OZ previewWithdraw.
    function previewWithdraw(uint256 assets) public view returns (uint256) {
        uint256 numerator = assets * (totalSupply + _virtualShares());
        uint256 denominator = totalAssets() + 1;
        return (numerator + denominator - 1) / denominator;
    }

    function deposit(uint256 assets, address receiver) external returns (uint256 shares) {
        shares = previewDeposit(assets);
        _deposit(msg.sender, receiver, assets, shares);
    }

    function mint(uint256 shares, address receiver) external returns (uint256 assets) {
        assets = previewMint(shares);
        _deposit(msg.sender, receiver, assets, shares);
    }

    function withdraw(uint256 assets, address receiver, address owner) external returns (uint256 shares) {
        shares = previewWithdraw(assets);
        _withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function redeem(uint256 shares, address receiver, address owner) external returns (uint256 assets) {
        assets = previewRedeem(shares);
        _withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function _deposit(address caller, address receiver, uint256 assets, uint256 shares) internal {
        require(asset.transferFrom(caller, address(this), assets), "transferFrom");
        totalSupply += shares;
        balanceOf[receiver] += shares;
        emit Transfer(address(0), receiver, shares);
        emit Deposit(caller, receiver, assets, shares);
    }

    function _withdraw(address caller, address receiver, address owner, uint256 assets, uint256 shares) internal {
        if (caller != owner) {
            uint256 allowed = allowance[owner][caller];
            if (allowed != type(uint256).max) {
                require(allowed >= shares, "allowance");
                allowance[owner][caller] = allowed - shares;
            }
        }
        require(balanceOf[owner] >= shares, "shares");
        balanceOf[owner] -= shares;
        totalSupply -= shares;
        require(asset.transfer(receiver, assets), "transfer");
        emit Transfer(owner, address(0), shares);
        emit Withdraw(caller, receiver, owner, assets, shares);
    }

    // --- share ERC20 surface -------------------------------------------------
    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        _transferShares(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) {
            require(allowed >= amount, "allowance");
            allowance[from][msg.sender] = allowed - amount;
        }
        _transferShares(from, to, amount);
        return true;
    }

    function _transferShares(address from, address to, uint256 amount) internal {
        require(balanceOf[from] >= amount, "shares");
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
    }
}

/// ---------------------------------------------------------------------------
/// Invariant handler: bounded deposit / donate / redeem / transfer actions.
/// Ghost variables track every asset wei crossing the vault boundary.
/// ---------------------------------------------------------------------------
contract ERC4626HandlerV2 is Test {
    MockERC20V2 public token;
    Vault4626V2 public vault;
    address[] public actors;

    uint256 public ghostIn; // deposits + donations
    uint256 public ghostOut; // redeem payouts

    constructor(MockERC20V2 token_, Vault4626V2 vault_, address[] memory actors_) {
        token = token_;
        vault = vault_;
        actors = actors_;
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % actors.length];
    }

    function deposit(uint256 actorSeed, uint256 assets) public {
        address actor = _actor(actorSeed);
        assets = bound(assets, 1, 1e22);
        vm.prank(actor);
        vault.deposit(assets, actor);
        ghostIn += assets;
    }

    /// @dev The attack primitive: a direct transfer that inflates totalAssets
    ///      without minting shares. Donor is actors[0] (the attacker seat).
    function donate(uint256 assets) public {
        assets = bound(assets, 1, 1e22);
        vm.prank(actors[0]);
        token.transfer(address(vault), assets);
        ghostIn += assets;
    }

    function redeem(uint256 actorSeed, uint256 shares) public {
        address actor = _actor(actorSeed);
        shares = bound(shares, 0, vault.balanceOf(actor));
        if (shares == 0) return;
        vm.prank(actor);
        uint256 assets = vault.redeem(shares, actor, actor);
        ghostOut += assets;
    }

    function transferShares(uint256 fromSeed, uint256 toSeed, uint256 amount) public {
        address from = _actor(fromSeed);
        address to = _actor(toSeed);
        amount = bound(amount, 0, vault.balanceOf(from));
        if (amount == 0 || from == to) return;
        vm.prank(from);
        vault.transfer(to, amount);
    }
}

/// ---------------------------------------------------------------------------
/// Invariant suite (offset = 6)
/// ---------------------------------------------------------------------------
contract ERC4626InflationInvariantV2Test is Test {
    MockERC20V2 internal token;
    Vault4626V2 internal vault;
    ERC4626HandlerV2 internal handler;
    address[] internal actors;

    function setUp() public {
        token = new MockERC20V2();
        vault = new Vault4626V2(token, 6);
        actors.push(makeAddr("attacker"));
        actors.push(makeAddr("victim"));
        actors.push(makeAddr("alice"));
        for (uint256 i = 0; i < actors.length; i++) {
            token.mint(actors[i], 1e30);
            vm.prank(actors[i]);
            token.approve(address(vault), type(uint256).max);
        }
        handler = new ERC4626HandlerV2(token, vault, actors);
        targetContract(address(handler));
        bytes4[] memory selectors = new bytes4[](4);
        selectors[0] = handler.deposit.selector;
        selectors[1] = handler.donate.selector;
        selectors[2] = handler.redeem.selector;
        selectors[3] = handler.transferShares.selector;
        targetSelector(FuzzSelector(address(handler), selectors));
    }

    /// Dead line 1: every wei inside the vault is accounted for by ghost flows.
    /// Donations cannot create or destroy assets, only reprice shares.
    function invariant_totalAssetsConserved() public view {
        assertEq(vault.totalAssets() + handler.ghostOut(), handler.ghostIn());
    }

    /// Dead line 2: share balances always sum to totalSupply.
    function invariant_sharesConserved() public view {
        uint256 sum;
        for (uint256 i = 0; i < actors.length; i++) {
            sum += vault.balanceOf(actors[i]);
        }
        assertEq(sum, vault.totalSupply());
    }

    /// Dead line 3: conversions round-trip loss-only, never mint money.
    function invariant_roundTripLossOnly() public view {
        uint256[4] memory assetProbes = [uint256(1), 1e6, 1e18, 1e22];
        for (uint256 i = 0; i < assetProbes.length; i++) {
            uint256 x = assetProbes[i];
            assertLe(vault.convertToAssets(vault.convertToShares(x)), x);
        }
        uint256[3] memory shareProbes = [uint256(1), 1e6, 1e24];
        for (uint256 i = 0; i < shareProbes.length; i++) {
            uint256 s = shareProbes[i];
            assertLe(vault.convertToShares(vault.convertToAssets(s)), s);
        }
    }

    /// Dead line 4 (V2, tightened): the vault is always solvent — redeeming
    /// every holder cannot pay out more than totalAssets, exactly, with no
    /// +1 wei slack. sum floor(s_i*(A+1)/(S+v)) <= S*(A+1)/(S+v) <= A
    /// because the reachable-state invariant S <= v*A holds.
    function invariant_vaultSolvent() public view {
        uint256 claim;
        for (uint256 i = 0; i < actors.length; i++) {
            claim += vault.convertToAssets(vault.balanceOf(actors[i]));
        }
        assertLe(claim, vault.totalAssets());
    }
}

/// ---------------------------------------------------------------------------
/// Unit + fuzz regression: the inflation attack itself
/// ---------------------------------------------------------------------------
contract ERC4626InflationV2Test is Test {
    address internal attacker = makeAddr("attacker");
    address internal victim = makeAddr("victim");
    address internal alice = makeAddr("alice");

    function _deploy(uint8 offset) internal returns (MockERC20V2 token, Vault4626V2 vault) {
        token = new MockERC20V2();
        vault = new Vault4626V2(token, offset);
    }

    function _fund(MockERC20V2 token, Vault4626V2 vault, address who, uint256 amount) internal {
        token.mint(who, amount);
        vm.prank(who);
        token.approve(address(vault), type(uint256).max);
    }

    /// First deposit of 1 wei mints exactly 10**offset shares: the virtual
    /// share tranche is what absorbs the attacker's own donation.
    function test_firstDepositMintsVirtualOffsetShares() public {
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(6);
        _fund(token, vault, attacker, 1);
        vm.prank(attacker);
        uint256 shares = vault.deposit(1, attacker);
        assertEq(shares, 1e6);
        assertEq(vault.decimals(), 24);
    }

    /// Canonical attack at offset 6: attacker seeds 1 wei, donates 1e18,
    /// victim deposits 1e18. Victim shares are NOT zeroed, victim recovers
    /// ~everything, attacker redeems ~half the donation and eats the loss.
    function test_inflationAttack_offset6_victimProtected() public {
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(6);
        uint256 donation = 1e18;
        uint256 victimAssets = 1e18;
        _fund(token, vault, attacker, 1 + donation);
        _fund(token, vault, victim, victimAssets);

        vm.prank(attacker);
        vault.deposit(1, attacker);
        vm.prank(attacker);
        token.transfer(address(vault), donation);

        vm.prank(victim);
        uint256 victimShares = vault.deposit(victimAssets, victim);
        assertGt(victimShares, 0);

        vm.prank(victim);
        uint256 victimOut = vault.redeem(victimShares, victim, victim);
        assertGe(victimOut, (victimAssets * 99) / 100);

        uint256 attackerShares = vault.balanceOf(attacker);
        vm.prank(attacker);
        uint256 attackerOut = vault.redeem(attackerShares, attacker, attacker);
        assertLt(attackerOut, donation); // attack burns money
        assertLe(attackerOut, (donation * 51) / 100);
    }

    /// Characterization at offset 0 (OZ default), SINGLE victim: a donation
    /// larger than ~2x the victim deposit CAN still zero the victim's
    /// shares, but the attacker redeems only ~half of (donation + victim)
    /// and still loses ~25% of the donation. Unprofitable against one
    /// victim is NOT unprofitable against a sequence — see the multi-victim
    /// reproduction below. A larger offset is what protects each victim.
    function test_inflationAttack_offset0_unprofitableButVictimZeroed() public {
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(0);
        uint256 donation = 1e18;
        uint256 victimAssets = 5e17;
        _fund(token, vault, attacker, 1 + donation);
        _fund(token, vault, victim, victimAssets);

        vm.prank(attacker);
        vault.deposit(1, attacker);
        vm.prank(attacker);
        token.transfer(address(vault), donation);

        vm.prank(victim);
        uint256 victimShares = vault.deposit(victimAssets, victim);
        assertEq(victimShares, 0);

        uint256 attackerShares = vault.balanceOf(attacker);
        vm.prank(attacker);
        uint256 attackerOut = vault.redeem(attackerShares, attacker, attacker);
        assertLt(attackerOut, donation); // still a losing attack
        assertGt(attackerOut, donation / 2);
    }

    /// Donations accrue to existing holders pro-rata (yield-by-transfer).
    function test_donationAccruesToHolders() public {
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(6);
        _fund(token, vault, alice, 1e18);
        _fund(token, vault, attacker, 1e17);
        vm.prank(alice);
        uint256 shares = vault.deposit(1e18, alice);
        vm.prank(attacker);
        token.transfer(address(vault), 1e17);
        vm.prank(alice);
        uint256 out = vault.redeem(shares, alice, alice);
        assertGt(out, 1e18);
        assertLe(out, 11e17);
    }

    /// mint/withdraw ceil-rounding round-trip never creates assets.
    function test_mintWithdrawRoundTrip() public {
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(6);
        _fund(token, vault, alice, 1e24);
        vm.prank(alice);
        uint256 paid = vault.mint(1e24, alice);
        uint256 balBefore = token.balanceOf(alice);
        vm.prank(alice);
        uint256 burned = vault.withdraw(paid, alice, alice);
        assertLe(burned, 1e24);
        assertEq(token.balanceOf(alice) - balBefore, paid);
    }

    /// Fuzz (V2 quantifier): for any offset in [0, 18], any donation and
    /// any SINGLE victim size, the attacker can never redeem more than he
    /// put in, and the victim can never redeem more than she deposited.
    /// This does NOT extend to victim sequences; the exact sequence
    /// threshold is fuzzed in testFuzz_cumulativeZeroMint_exactThreshold.
    function testFuzz_singleVictimAttackNeverProfitable(uint256 donation, uint256 victimAssets, uint8 offsetSeed)
        public
    {
        uint8 offset = uint8(bound(offsetSeed, 0, 18));
        donation = bound(donation, 1, 1e24);
        victimAssets = bound(victimAssets, 1, 1e24);
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(offset);
        _fund(token, vault, attacker, 1 + donation);
        _fund(token, vault, victim, victimAssets);

        vm.prank(attacker);
        vault.deposit(1, attacker);
        vm.prank(attacker);
        token.transfer(address(vault), donation);
        vm.prank(victim);
        uint256 victimShares = vault.deposit(victimAssets, victim);

        uint256 victimOut;
        if (victimShares > 0) {
            vm.prank(victim);
            victimOut = vault.redeem(victimShares, victim, victim);
        }
        uint256 attackerShares = vault.balanceOf(attacker);
        vm.prank(attacker);
        uint256 attackerOut = vault.redeem(attackerShares, attacker, attacker);

        assertLe(attackerOut, donation + 1);
        assertLe(victimOut, victimAssets);
        assertLe(attackerOut + victimOut, donation + victimAssets + 1);
    }

    /// Exact zero-share threshold at the attack state (V2, replaces the
    /// loose donation/100000 bound): after seed 1 wei + donation D at
    /// offset 6, A = D + 1 and S = 10**6, so
    ///   u_min = ceil((A + 1) / (S + 10**6)) = ceil((D + 2) / 2_000_000).
    /// Depositing u_min mints > 0 shares; depositing u_min - 1 mints 0.
    /// Both sides of the boundary are asserted, so the threshold is exact,
    /// not conservative.
    function testFuzz_offset6_exactZeroShareThreshold(uint256 donation) public {
        donation = bound(donation, 1, 1e24);
        uint256 uMin = (donation + 2 + 2_000_000 - 1) / 2_000_000; // ceil

        (MockERC20V2 token, Vault4626V2 vault) = _deploy(6);
        _fund(token, vault, attacker, 1 + donation);
        _fund(token, vault, victim, uMin);
        vm.prank(attacker);
        vault.deposit(1, attacker);
        vm.prank(attacker);
        token.transfer(address(vault), donation);

        // one wei below the threshold: zero shares (preview, no state change)
        if (uMin > 1) {
            assertEq(vault.previewDeposit(uMin - 1), 0);
        }
        vm.prank(victim);
        uint256 victimShares = vault.deposit(uMin, victim);
        assertGt(victimShares, 0);
    }

    /// Exact zero-share threshold at arbitrary reachable states (V2):
    /// for any offset in [0, 18] and any state reached by two deposits plus
    /// a donation, with A = totalAssets, S = totalSupply, v = 10**offset,
    ///   convertToShares(u) > 0  iff  u >= ceil((A + 1) / (S + v)).
    /// Proof: floor(u*(S+v)/(A+1)) >= 1 iff u*(S+v) >= A+1.
    function testFuzz_exactZeroShareThreshold_arbitraryState(
        uint8 offsetSeed,
        uint256 seedDeposit,
        uint256 secondDeposit,
        uint256 donation,
        uint256 probe
    ) public {
        uint8 offset = uint8(bound(offsetSeed, 0, 18));
        seedDeposit = bound(seedDeposit, 1, 1e18);
        secondDeposit = bound(secondDeposit, 0, 1e18);
        donation = bound(donation, 0, 1e24);
        probe = bound(probe, 0, 1e24);
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(offset);
        _fund(token, vault, alice, seedDeposit + secondDeposit + donation);
        vm.prank(alice);
        vault.deposit(seedDeposit, alice);
        if (secondDeposit > 0) {
            vm.prank(alice);
            vault.deposit(secondDeposit, alice);
        }
        if (donation > 0) {
            vm.prank(alice);
            token.transfer(address(vault), donation);
        }

        uint256 a = vault.totalAssets();
        uint256 denom = vault.totalSupply() + 10 ** uint256(offset);
        uint256 uMin = (a + 1 + denom - 1) / denom; // ceil((A+1)/(S+v)), >= 1

        assertEq(vault.convertToShares(probe) > 0, probe >= uMin);
        assertGt(vault.convertToShares(uMin), 0);
        if (uMin > 1) {
            assertEq(vault.convertToShares(uMin - 1), 0);
        }
    }

    /// Fuzz: conversion round-trips are loss-only at arbitrary vault states
    /// reached by a seed deposit plus a donation.
    function testFuzz_convertRoundTripLossOnly(uint256 seedDeposit, uint256 donation, uint256 probe) public {
        seedDeposit = bound(seedDeposit, 1, 1e24);
        donation = bound(donation, 0, 1e24);
        probe = bound(probe, 0, 1e24);
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(6);
        _fund(token, vault, alice, seedDeposit + donation);
        vm.prank(alice);
        vault.deposit(seedDeposit, alice);
        if (donation > 0) {
            vm.prank(alice);
            token.transfer(address(vault), donation);
        }
        assertLe(vault.convertToAssets(vault.convertToShares(probe)), probe);
        assertLe(vault.convertToShares(vault.convertToAssets(probe)), probe);
        // preview functions must agree with the conversions they preview
        assertEq(vault.previewDeposit(probe), vault.convertToShares(probe));
        assertEq(vault.previewRedeem(probe), vault.convertToAssets(probe));
        // ceil previews never undercharge: paying previewMint / burning
        // previewWithdraw always covers the requested amount
        assertGe(vault.convertToShares(vault.previewMint(probe)), probe);
        assertGe(vault.convertToAssets(vault.previewWithdraw(probe)), probe);
    }

    // -----------------------------------------------------------------------
    // V2 core finding: multi-victim zero-mint sequences ARE profitable.
    //
    // Setup: attacker seeds 1 wei (mints v = 10**offset shares, S = v),
    // donates D (A = D + 1). A victim deposit u mints
    // floor(u*(S+v)/(A+1)) = floor(2*v*u/(A+1)) shares, i.e. zero iff
    // 2*v*u < A + 1. A zero-mint deposit raises A but not S, so the
    // condition only gets easier: the same u stays zero-mint forever.
    // After cumulative zero-mint deposits U, attacker redeems his v shares
    // for floor(v*(D+U+2)/(2*v)) = floor((D+U+2)/2), independent of offset.
    // Cost was D + 1, so:
    //     profit > 0  iff  U >= D + 2        (exact and sharp)
    // The offset does not remove the profit; it raises the victim count
    // needed, because each zero-mint u must satisfy u < (A+1)/(2*v):
    // ~2*v equal-size victims, or ~2*v*ln(2) optimally growing deposits
    // (offset 6: ~2,000,000 / ~1,386,294 victims). Every such victim
    // deposits into previewDeposit(u) == 0, which is the practical barrier.
    // -----------------------------------------------------------------------

    /// Reproduction, offset 0, equal-size victims: D = 1e18, u = 5e17 is
    /// the largest zero-mint deposit (2*u = 1e18 < D + 2). Two victims
    /// exactly break even; the third makes the attacker profit 2.5e17.
    function test_multiVictimZeroMint_offset0_attackerProfits() public {
        uint256 donation = 1e18;
        uint256 u = 5e17;
        (MockERC20V2 token, Vault4626V2 vault) = _deploy(0);
        _fund(token, vault, attacker, 1 + donation);
        vm.prank(attacker);
        vault.deposit(1, attacker);
        vm.prank(attacker);
        token.transfer(address(vault), donation);

        for (uint256 i = 0; i < 3; i++) {
            address v_i = address(uint160(0xA0000 + i));
            _fund(token, vault, v_i, u);
            vm.prank(v_i);
            uint256 shares = vault.deposit(u, v_i);
            assertEq(shares, 0); // every victim is zeroed
        }
        assertEq(vault.totalAssets(), 1 + donation + 3 * u);
        assertEq(vault.totalSupply(), 1); // S never moved

        uint256 attackerShares = vault.balanceOf(attacker);
        vm.prank(attacker);
        uint256 attackerOut = vault.redeem(attackerShares, attacker, attacker);
        emit log_named_uint("attackerOut", attackerOut);
        emit log_named_uint("attackerProfit", attackerOut - (donation + 1));
        assertEq(attackerOut, 1_250_000_000_000_000_001);
        assertEq(attackerOut - (donation + 1), 250_000_000_000_000_000);
    }

    /// Boundary sharpness, offset 0: cumulative U = D breaks even exactly,
    /// U = D + 2 profits exactly 1 wei, and optimally sized deposits need
    /// only 2 victims (u1 = 5e17, then u2 = 7.5e17 still zero-mints
    /// because A grew). One victim can never profit (fuzzed above).
    function test_multiVictimZeroMint_offset0_thresholdSharp() public {
        uint256 donation = 1e18;

        // U = D exactly: profit 0.
        {
            (MockERC20V2 token, Vault4626V2 vault) = _deploy(0);
            _fund(token, vault, attacker, 1 + donation);
            _fund(token, vault, victim, donation);
            vm.prank(attacker);
            vault.deposit(1, attacker);
            vm.prank(attacker);
            token.transfer(address(vault), donation);
            vm.prank(victim);
            assertEq(vault.deposit(5e17, victim), 0);
            vm.prank(victim);
            assertEq(vault.deposit(5e17, victim), 0);
            vm.prank(attacker);
            uint256 out = vault.redeem(1, attacker, attacker);
            assertEq(out, donation + 1);
        }

        // U = D + 2 exactly: profit exactly 1 wei.
        {
            (MockERC20V2 token, Vault4626V2 vault) = _deploy(0);
            _fund(token, vault, attacker, 1 + donation);
            _fund(token, vault, victim, donation + 2);
            vm.prank(attacker);
            vault.deposit(1, attacker);
            vm.prank(attacker);
            token.transfer(address(vault), donation);
            vm.prank(victim);
            assertEq(vault.deposit(5e17, victim), 0);
            vm.prank(victim);
            assertEq(vault.deposit(5e17, victim), 0);
            vm.prank(victim);
            assertEq(vault.deposit(2, victim), 0);
            vm.prank(attacker);
            uint256 out = vault.redeem(1, attacker, attacker);
            assertEq(out, donation + 2);
        }

        // Optimally sized: 2 victims suffice.
        {
            (MockERC20V2 token, Vault4626V2 vault) = _deploy(0);
            _fund(token, vault, attacker, 1 + donation);
            _fund(token, vault, victim, 5e17);
            _fund(token, vault, alice, 75e16);
            vm.prank(attacker);
            vault.deposit(1, attacker);
            vm.prank(attacker);
            token.transfer(address(vault), donation);
            vm.prank(victim);
            assertEq(vault.deposit(5e17, victim), 0);
            vm.prank(alice);
            assertEq(vault.deposit(75e16, alice), 0);
            vm.prank(attacker);
            uint256 out = vault.redeem(1, attacker, attacker);
            assertEq(out - (donation + 1), 125_000_000_000_000_000);
        }
    }

    /// Fuzz the exact sequence threshold: equal-size zero-mint deposits
    /// (chunk = largest zero-mint size at the initial state, which stays
    /// zero-mint as A grows), offsets 0..2 so the victim count needed to
    /// cross U = D + 2 stays loop-feasible. Asserts the closed form
    /// attackerOut == floor((D+U+2)/2) and profit > 0 iff U >= D + 2;
    /// in particular cumulative U <= D + 1 always leaves profit <= 0.
    /// The closed form is offset-independent (see derivation above), so
    /// offsets 0..2 fuzz the same identity that governs offset 6/18,
    /// where crossing needs ~1.4e6 / ~1.4e18 victims and cannot be looped.
    /// forge-config: default.fuzz.runs = 2000
    function testFuzz_cumulativeZeroMint_exactThreshold(uint8 offsetSeed, uint256 donationRaw, uint256 nRaw)
        public
    {
        uint8 offset = uint8(bound(offsetSeed, 0, 2));
        uint256 v = 10 ** uint256(offset);
        uint256 donation = bound(donationRaw, 4 * v, 1e24);
        // largest u with 2*v*u < donation + 2
        uint256 u = (donation + 1) / (2 * v);
        uint256 n = bound(nRaw, 1, 2 * v + 2);
        uint256 cumulative = n * u;

        (MockERC20V2 token, Vault4626V2 vault) = _deploy(offset);
        _fund(token, vault, attacker, 1 + donation);
        _fund(token, vault, victim, cumulative);
        vm.prank(attacker);
        vault.deposit(1, attacker);
        vm.prank(attacker);
        token.transfer(address(vault), donation);

        for (uint256 i = 0; i < n; i++) {
            vm.prank(victim);
            assertEq(vault.deposit(u, victim), 0);
        }
        assertEq(vault.totalSupply(), v);

        vm.prank(attacker);
        uint256 attackerOut = vault.redeem(v, attacker, attacker);
        assertEq(attackerOut, (donation + cumulative + 2) / 2);
        assertEq(attackerOut > donation + 1, cumulative >= donation + 2);
        if (cumulative <= donation + 1) {
            assertLe(attackerOut, donation + 1);
        }
    }
}
