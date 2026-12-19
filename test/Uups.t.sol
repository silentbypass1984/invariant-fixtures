// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// Minimal UUPS proxy (ERC-1967 slot + delegatecall fallback + upgradeToAndCall
//         living in the logic contract), all in one file, semantics mirroring OZ
//         ERC1967Proxy / UUPSUpgradeable / Initializable as closely as a mock can.
// @dev Quantifier notes, stated before the tests so nobody over-reads them:
//      - "Only owner can upgrade" is asserted for EOAs calling through the proxy.
//        It says nothing about a compromised owner key or a logic contract whose
//        storage layout reinterprets the owner slot (see EvilLayoutV2V2 test: a
//        layout-mismatched upgrade can brick upgradeability entirely).
//      - "Initialize runs once" holds per proxy storage. A proxy deployed WITHOUT
//        init data can be initialized by the first caller, attacker included;
//        bundling initialize into the proxy constructor call is load-bearing.
//      - "Storage preserved across upgrade" holds only if V2 keeps V1's layout
//        prefix. The EVM preserves slots, not meanings.
//
// V2 additions (post cross-verification finding, four quantifier corrections):
//      - onlyProxy is an ENTRY constraint, not a whole-call constraint: slot==self
//        at entry does not imply slot==self (or slot==outer target) at return.
//        A nested upgrade inside upgrade data succeeds and the outer frame keeps
//        executing the outer logic's code/layout against shared storage.
//      - proxiableUUID is a compatibility CLAIM, not a behavior proof: a logic
//        can answer the correct UUID and have no upgrade entry point at all.
//        Upgrading to it succeeds and bricks upgradeability by absence.
//      - Initializer quantifier is "at most once PER VERSION", strictly
//        increasing, gaps allowed: 1->3 succeeds, 3->2 is permanently dead.
//        This mock mirrors OZ 4.x uint8 semantics where 255 is terminal;
//        OZ 5.x uses uint64 versions (ERC-7201) and 255 is NOT a cap there.
//        That 5.x difference is annotated, not modeled.
//      - Packed-layout misalignment does not just zero the owner: it can read a
//        nonzero mixed-byte address, silently CHANGING the authorized subject
//        to a derived address. Field pollution and subject change are distinct.
//      - EIP-6780 selfdestruct on a proxy not created in the killing tx sweeps
//        balance but leaves code/storage/authorization intact: upgrade repair
//        works, swept funds do not come back.

bytes32 constant IMPL_SLOT_V2 = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbd;

interface IProxiableV2 {
    function proxiableUUID() external view returns (bytes32);
}

/// @notice ERC-1967 proxy: stores implementation in the namespaced slot, delegatecalls
///         everything else. Its own `implementation()` getter shadows any logic
///         function with the same selector (characterized in tests).
contract MiniProxyV2 {
    event Upgraded(address indexed implementation);

    error InvalidImplementation(address impl);
    error DelegateCallFailed();

    constructor(address impl, bytes memory data) payable {
        if (impl.code.length == 0) revert InvalidImplementation(impl);
        assembly {
            sstore(IMPL_SLOT_V2, impl)
        }
        emit Upgraded(impl);
        if (data.length > 0) {
            (bool ok, bytes memory ret) = impl.delegatecall(data);
            if (!ok) {
                assembly {
                    revert(add(ret, 32), mload(ret))
                }
            }
        }
    }

    function implementation() external view returns (address impl) {
        assembly {
            impl := sload(IMPL_SLOT_V2)
        }
    }

    fallback() external payable {
        address impl;
        assembly {
            impl := sload(IMPL_SLOT_V2)
        }
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), impl, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }

    receive() external payable {
        // Empty calldata still delegatecalls into the logic's receive().
        address impl;
        assembly {
            impl := sload(IMPL_SLOT_V2)
        }
        (bool ok,) = impl.delegatecall("");
        if (!ok) revert DelegateCallFailed();
    }
}

/// @notice Initializable + UUPS base. Storage layout prefix shared by V1/V2:
///         slot0: _initialized(1B) + _initializing(1B) + owner(20B)
///         slot1: value, slot2: counter, slot3: lastSender, slot4: lastValue
abstract contract LogicBaseV2 {
    uint8 private _initialized;
    bool private _initializing;
    address public owner;
    uint256 public value;
    uint256 public counter;
    address public lastSender;
    uint256 public lastValue;

    /// @dev The logic contract's own address, baked in at deploy time. onlyProxy
    ///      compares address(this) against it to detect delegatecall context.
    address private immutable __self = address(this);

    event Upgraded(address indexed implementation);

    error AlreadyInitialized();
    error NotOwner(address caller);
    error OnlyProxy();
    error NotDelegated();
    error InvalidImplementation(address impl);
    error UnsupportedProxiableUUID(bytes32 uuid);
    error NonPayableUpgrade();

    modifier initializer() {
        if (_initialized != 0) revert AlreadyInitialized();
        _initialized = 1;
        _initializing = true;
        _;
        _initializing = false;
    }

    modifier reinitializer(uint8 version) {
        if (_initializing || _initialized >= version) revert AlreadyInitialized();
        _initialized = version;
        _initializing = true;
        _;
        _initializing = false;
    }

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier onlyProxy() {
        if (address(this) == __self || _getImplementation() != __self) revert OnlyProxy();
        _;
    }

    modifier notDelegated() {
        if (address(this) != __self) revert NotDelegated();
        _;
    }

    constructor() {
        // Lock the implementation contract itself: initialize() on it is dead forever.
        _initialized = 255;
    }

    function initializedVersion() external view returns (uint8) {
        return _initialized;
    }

    function initialize(address owner_) external initializer {
        owner = owner_;
    }

    function proxiableUUID() external view notDelegated returns (bytes32) {
        return IMPL_SLOT_V2;
    }

    function upgradeToAndCall(address newImpl, bytes calldata data) external payable onlyProxy onlyOwner {
        if (newImpl.code.length == 0) revert InvalidImplementation(newImpl);
        try IProxiableV2(newImpl).proxiableUUID() returns (bytes32 uuid) {
            if (uuid != IMPL_SLOT_V2) revert UnsupportedProxiableUUID(uuid);
        } catch {
            revert InvalidImplementation(newImpl);
        }
        if (data.length == 0 && msg.value > 0) revert NonPayableUpgrade();
        assembly {
            sstore(IMPL_SLOT_V2, newImpl)
        }
        emit Upgraded(newImpl);
        if (data.length > 0) {
            (bool ok, bytes memory ret) = newImpl.delegatecall(data);
            if (!ok) {
                assembly {
                    revert(add(ret, 32), mload(ret))
                }
            }
        }
    }

    function setValue(uint256 v) external {
        value = v;
        counter++;
    }

    function deposit() external payable {
        lastSender = msg.sender;
        lastValue = msg.value;
    }

    receive() external payable {
        lastSender = msg.sender;
        lastValue = msg.value;
    }

    /// @dev Selector shadow probe: never reachable through MiniProxyV2, whose own
    ///      implementation() wins. Direct call returns the sentinel.
    function implementation() external pure returns (uint256) {
        return 999;
    }

    function _getImplementation() internal view returns (address impl) {
        assembly {
            impl := sload(IMPL_SLOT_V2)
        }
    }
}

contract LogicV1V2 is LogicBaseV2 {
    function version() external pure returns (uint256) {
        return 1;
    }

    /// @dev Exists only in V1. After upgrading to V2 this selector is gone and
    ///      calls through the proxy revert (no fallback in the logic).
    function legacy() external pure returns (uint256) {
        return 111;
    }

    /// @dev Permissionless on purpose, to characterize selfdestruct reachability
    ///      through delegatecall. Never ship this.
    function kill() external {
        selfdestruct(payable(msg.sender));
    }
}

contract LogicV2V2 is LogicBaseV2 {
    /// @dev Appended after V1's layout prefix (slot5). Prefix untouched.
    uint256 public extra;

    function version() external pure returns (uint256) {
        return 2;
    }

    function setExtra(uint256 v) external {
        extra = v;
    }

    /// @dev Migration meant to run via upgradeToAndCall data. At most once for
    ///      version 2 specifically (see V2 header note), not "exactly once" overall.
    function migrate(uint256 v) external reinitializer(2) {
        extra = v;
    }

    /// @dev Version 3 migration: reachable directly from version 1 (gap allowed),
    ///      after which version 2 is permanently dead.
    function migrate3(uint256 v) external reinitializer(3) {
        extra = v;
    }

    /// @dev Generic versioned migration for the strict-increase fuzz.
    function migrateTo(uint8 version) external reinitializer(version) {}

    /// @dev OZ 4.x _disableInitializers analogue: 255 is terminal for uint8.
    function disableInitializers() external reinitializer(255) {}

    /// @dev Nested upgrade from inside upgrade data, then keep writing with THIS
    ///      logic's layout. The delegatecall preserves msg.sender (the owner)
    ///      and address(this) (the proxy), so the inner upgradeToAndCall passes
    ///      onlyProxy + onlyOwner while slot still points at this logic. After
    ///      it returns, slot points at `inner`, but this frame still executes
    ///      this logic's code: `extra = v` writes slot5 per this layout.
    function nestedUpgradeThenWrite(address inner, uint256 v) external {
        (bool ok, bytes memory ret) =
            address(this).delegatecall(abi.encodeCall(LogicBaseV2.upgradeToAndCall, (inner, bytes(""))));
        if (!ok) {
            assembly {
                revert(add(ret, 32), mload(ret))
            }
        }
        extra = v;
    }
}

/// @notice No proxiableUUID at all: upgrade target must be rejected.
contract NonUUPSV2 {
    uint256 public x;

    function setX(uint256 v) external {
        x = v;
    }
}

/// @notice Answers proxiableUUID with the wrong slot: must be rejected.
contract WrongUUIDV2 {
    function proxiableUUID() external pure returns (bytes32) {
        return bytes32(uint256(0xdead));
    }
}

/// @notice UUPS-valid but storage-layout-mismatched: its first variable eats slot0
///         (where _initialized/_initializing/owner live) and its `owner` reads a
///         different slot that was never written. Upgrading to it succeeds and
///         then nobody can ever upgrade again: upgradeability bricked by layout.
contract EvilLayoutV2V2 {
    uint256 public slot0Eater; // collides with _initialized/_initializing/owner
    uint256 public filler1;
    uint256 public filler2;
    address public owner; // slot3: in V1 layout this is lastSender, usually zero

    address private immutable __self = address(this);

    error NotOwner(address caller);
    error OnlyProxy();

    function proxiableUUID() external view returns (bytes32) {
        require(address(this) == __self, "delegated");
        return IMPL_SLOT_V2;
    }

    function upgradeToAndCall(address newImpl, bytes calldata) external payable {
        if (address(this) == __self) revert OnlyProxy();
        if (msg.sender != owner) revert NotOwner(msg.sender);
        assembly {
            sstore(IMPL_SLOT_V2, newImpl)
        }
    }

    function version() external pure returns (uint256) {
        return 666;
    }
}

/// @notice Correct proxiableUUID, NO upgradeToAndCall at all. The UUID check
///         passes, the upgrade to it succeeds, and upgradeability is bricked by
///         absence of the entry point -- not by a wrong owner, not by layout.
///         proxiableUUID proves a compatibility claim, nothing about behavior.
contract BrickedUUIDV2 {
    address private immutable __self = address(this);

    function proxiableUUID() external view returns (bytes32) {
        require(address(this) == __self, "delegated");
        return IMPL_SLOT_V2;
    }

    function version() external pure returns (uint256) {
        return 404;
    }
    // Deliberately no upgradeToAndCall, no fallback: the selector is simply gone.
}

/// @notice Packed-layout misalignment: V1 slot0 packs _initialized(1B) +
///         _initializing(1B) + owner(20B at byte offset 2). This logic packs
///         head(1B) + owner(20B at byte offset 1), so its `owner` reads mixed
///         bytes: the _initializing byte plus the low 19 bytes of the real
///         owner, shifted. The result is generally a NONZERO derived address:
///         the authorized subject silently changes instead of bricking to zero.
contract EvilPackedV2 {
    uint8 public head; // byte offset 0
    address public owner; // byte offset 1..20 (V1 owner sits at 2..21)

    address private immutable __self = address(this);

    error NotOwner(address caller);
    error OnlyProxy();

    function proxiableUUID() external view returns (bytes32) {
        require(address(this) == __self, "delegated");
        return IMPL_SLOT_V2;
    }

    function upgradeToAndCall(address newImpl, bytes calldata) external payable {
        if (address(this) == __self) revert OnlyProxy();
        if (msg.sender != owner) revert NotOwner(msg.sender);
        assembly {
            sstore(IMPL_SLOT_V2, newImpl)
        }
    }

    function version() external pure returns (uint256) {
        return 667;
    }
}

/// @notice Handler: random actors set values, attempt upgrades (owner and not),
///         attempt re-initialize, and poke the implementation directly.
contract UupsHandlerV2 is Test {
    MiniProxyV2 public proxy;
    LogicV1V2 public implV1;
    LogicV2V2 public implV2;
    address public owner;
    address[] public actors;

    address public ghostImpl;
    uint256 public ghostValue;
    uint256 public ghostDirectValue;
    uint256 public ghostNonOwnerUpgrades;
    uint256 public ghostReinitSuccesses;

    constructor(MiniProxyV2 proxy_, LogicV1V2 v1, LogicV2V2 v2, address owner_, address alice, address bob) {
        proxy = proxy_;
        implV1 = v1;
        implV2 = v2;
        owner = owner_;
        actors.push(owner_);
        actors.push(alice);
        actors.push(bob);
        ghostImpl = address(v1);
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % actors.length];
    }

    function setValue(uint256 v, uint256 actorSeed) external {
        v = bound(v, 0, 1e18);
        vm.prank(_actor(actorSeed));
        LogicBaseV2(payable(address(proxy))).setValue(v);
        ghostValue = v;
    }

    function upgrade(uint256 actorSeed, bool toV2) external {
        address actor = _actor(actorSeed);
        address target = toV2 ? address(implV2) : address(implV1);
        vm.prank(actor);
        try LogicBaseV2(payable(address(proxy))).upgradeToAndCall(target, "") {
            if (actor != owner) ghostNonOwnerUpgrades++;
            ghostImpl = target;
        } catch {}
    }

    function tryReinitialize(uint256 actorSeed) external {
        address actor = _actor(actorSeed);
        vm.prank(actor);
        try LogicBaseV2(payable(address(proxy))).initialize(actor) {
            ghostReinitSuccesses++;
        } catch {}
    }

    function directImplSet(uint256 v) external {
        v = bound(v, 0, 1e18);
        implV1.setValue(v); // direct call: writes impl storage, never proxy storage
        ghostDirectValue = v;
    }

    function tryInitImpl(uint256 actorSeed) external {
        address actor = _actor(actorSeed);
        vm.prank(actor);
        try implV1.initialize(actor) {
            ghostReinitSuccesses++; // must never happen: impl is locked at 255
        } catch {}
    }
}

contract UupsInvariantV2Test is Test {
    address internal owner = makeAddr("owner");
    address internal alice = makeAddr("alice");
    address internal bob = makeAddr("bob");

    LogicV1V2 internal implV1;
    LogicV2V2 internal implV2;
    MiniProxyV2 internal proxy;
    UupsHandlerV2 internal handler;

    function setUp() public {
        implV1 = new LogicV1V2();
        implV2 = new LogicV2V2();
        proxy = new MiniProxyV2(address(implV1), abi.encodeCall(LogicBaseV2.initialize, (owner)));
        handler = new UupsHandlerV2(proxy, implV1, implV2, owner, alice, bob);
        targetContract(address(handler));
        bytes4[] memory selectors = new bytes4[](5);
        selectors[0] = UupsHandlerV2.setValue.selector;
        selectors[1] = UupsHandlerV2.upgrade.selector;
        selectors[2] = UupsHandlerV2.tryReinitialize.selector;
        selectors[3] = UupsHandlerV2.directImplSet.selector;
        selectors[4] = UupsHandlerV2.tryInitImpl.selector;
        targetSelector(FuzzSelector({addr: address(handler), selectors: selectors}));
    }

    function _logic() internal view returns (LogicBaseV2) {
        return LogicBaseV2(payable(address(proxy)));
    }

    // ---------- invariants (arbitrary sequences) ----------

    function invariant_slotMatchesGhost() public view {
        bytes32 raw = vm.load(address(proxy), IMPL_SLOT_V2);
        assertEq(address(uint160(uint256(raw))), handler.ghostImpl());
        assertEq(proxy.implementation(), handler.ghostImpl());
    }

    function invariant_ownerAndInitVersionPinned() public view {
        assertEq(_logic().owner(), owner);
        assertEq(_logic().initializedVersion(), 1);
        assertEq(handler.ghostReinitSuccesses(), 0);
    }

    function invariant_valueSurvivesUpgrades() public view {
        assertEq(_logic().value(), handler.ghostValue());
    }

    function invariant_onlyOwnerUpgrades() public view {
        assertEq(handler.ghostNonOwnerUpgrades(), 0);
    }

    function invariant_implIsolatedAndLocked() public view {
        assertEq(implV1.owner(), address(0));
        assertEq(implV1.initializedVersion(), 255);
        assertEq(implV1.value(), handler.ghostDirectValue());
    }

    // ---------- unit / directed tests ----------

    function test_initializeOnceAndImplLocked() public {
        vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
        _logic().initialize(alice);
        vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
        implV1.initialize(alice);
        assertEq(_logic().owner(), owner);
    }

    function test_proxyWithoutInitDataIsFrontRunnable() public {
        // Honest characterization: no init data in constructor = first caller owns it.
        MiniProxyV2 bare = new MiniProxyV2(address(implV1), "");
        vm.prank(alice);
        LogicBaseV2(payable(address(bare))).initialize(alice);
        assertEq(LogicBaseV2(payable(address(bare))).owner(), alice);
    }

    function test_nonOwnerCannotUpgrade() public {
        vm.prank(alice);
        vm.expectRevert(abi.encodeWithSelector(LogicBaseV2.NotOwner.selector, alice));
        _logic().upgradeToAndCall(address(implV2), "");
        assertEq(proxy.implementation(), address(implV1));
    }

    function test_upgradePreservesStorageAndDropsLegacySelector() public {
        _logic().setValue(42);
        assertEq(LogicV1V2(payable(address(proxy))).legacy(), 111);
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.migrate, (7)));
        assertEq(proxy.implementation(), address(implV2));
        assertEq(_logic().value(), 42); // slot1 meaning preserved
        assertEq(_logic().owner(), owner);
        assertEq(LogicV2V2(payable(address(proxy))).version(), 2);
        assertEq(LogicV2V2(payable(address(proxy))).extra(), 7);
        assertEq(_logic().initializedVersion(), 2);
        // legacy() selector no longer exists in the logic: call reverts.
        (bool ok,) = address(proxy).call(abi.encodeWithSignature("legacy()"));
        assertFalse(ok);
    }

    function test_migrateRunsExactlyOnce() public {
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.migrate, (7)));
        // Downgrade then re-upgrade with the same migration data: reinitializer(2)
        // already consumed, whole upgrade reverts atomically, slot unchanged.
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV1), "");
        vm.prank(owner);
        vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.migrate, (9)));
        assertEq(proxy.implementation(), address(implV1));
    }

    function test_upgradeDataReenteringInitializeRevertsAtomically() public {
        vm.prank(owner);
        vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicBaseV2.initialize, (alice)));
        assertEq(proxy.implementation(), address(implV1)); // slot write rolled back
        assertEq(_logic().owner(), owner);
    }

    function test_upgradeToNonUUPSOrWrongUUIDOrEOAReverts() public {
        NonUUPSV2 plain = new NonUUPSV2();
        WrongUUIDV2 wrong = new WrongUUIDV2();
        vm.startPrank(owner);
        vm.expectRevert(abi.encodeWithSelector(LogicBaseV2.InvalidImplementation.selector, address(plain)));
        _logic().upgradeToAndCall(address(plain), "");
        vm.expectRevert(abi.encodeWithSelector(LogicBaseV2.UnsupportedProxiableUUID.selector, bytes32(uint256(0xdead))));
        _logic().upgradeToAndCall(address(wrong), "");
        vm.expectRevert(abi.encodeWithSelector(LogicBaseV2.InvalidImplementation.selector, alice));
        _logic().upgradeToAndCall(alice, ""); // EOA: no code
        vm.expectRevert(abi.encodeWithSelector(LogicBaseV2.InvalidImplementation.selector, address(0)));
        _logic().upgradeToAndCall(address(0), "");
        vm.stopPrank();
        assertEq(proxy.implementation(), address(implV1));
    }

    function test_upgradeDirectlyOnImplRevertsOnlyProxy() public {
        vm.prank(owner);
        vm.expectRevert(LogicBaseV2.OnlyProxy.selector);
        implV1.upgradeToAndCall(address(implV2), "");
    }

    function test_proxiableUUIDOnlyDirect() public {
        assertEq(implV1.proxiableUUID(), IMPL_SLOT_V2);
        vm.expectRevert(LogicBaseV2.NotDelegated.selector);
        IProxiableV2(address(proxy)).proxiableUUID();
    }

    function test_directImplCallsDoNotTouchProxyState() public {
        _logic().setValue(42);
        implV1.setValue(1000);
        assertEq(implV1.value(), 1000);
        assertEq(_logic().value(), 42);
    }

    function test_senderAndValuePassthrough() public {
        vm.deal(alice, 2 ether);
        vm.prank(alice);
        _logic().deposit{value: 1 ether}();
        assertEq(_logic().lastSender(), alice); // msg.sender survives delegatecall
        assertEq(_logic().lastValue(), 1 ether);
        assertEq(address(proxy).balance, 1 ether); // ETH lands on proxy, not impl
        assertEq(address(implV1).balance, 0);
        // Plain transfer: proxy receive() delegatecalls into logic receive().
        vm.prank(alice);
        (bool ok,) = address(proxy).call{value: 0.5 ether}("");
        assertTrue(ok);
        assertEq(_logic().lastSender(), alice);
        assertEq(_logic().lastValue(), 0.5 ether);
        assertEq(address(proxy).balance, 1.5 ether);
    }

    function test_proxyGetterShadowsLogicSelector() public {
        assertEq(implV1.implementation(), 999); // direct: logic's own function
        assertEq(proxy.implementation(), address(implV1)); // via proxy: proxy wins
    }

    function test_layoutMismatchUpgradeBricksUpgradeability() public {
        EvilLayoutV2V2 evil = new EvilLayoutV2V2();
        _logic().setValue(42);
        vm.prank(owner);
        _logic().upgradeToAndCall(address(evil), ""); // UUPS-valid, so it succeeds
        assertEq(proxy.implementation(), address(evil));
        assertEq(EvilLayoutV2V2(address(proxy)).version(), 666);
        // Evil's owner reads slot3 (V1's lastSender, never written here) = zero.
        assertEq(EvilLayoutV2V2(address(proxy)).owner(), address(0));
        // Nobody can upgrade back: owner check compares against address(0).
        vm.prank(owner);
        vm.expectRevert(abi.encodeWithSelector(EvilLayoutV2V2.NotOwner.selector, owner));
        EvilLayoutV2V2(address(proxy)).upgradeToAndCall(address(implV1), "");
        assertEq(proxy.implementation(), address(evil)); // bricked
    }

    function test_selfdestructThroughProxyCharacterized() public {
        LogicV1V2 freshImpl = new LogicV1V2();
        MiniProxyV2 freshProxy = new MiniProxyV2(address(freshImpl), abi.encodeCall(LogicBaseV2.initialize, (owner)));
        vm.deal(address(freshProxy), 1 ether);
        uint256 aliceBefore = alice.balance;
        vm.prank(alice);
        LogicV1V2(payable(address(freshProxy))).kill();
        // EIP-6780 (Cancun): selfdestruct only deletes code if the account was
        // created in the same transaction. Proxy was created in this test tx, so
        // deletion is scheduled; balance moves immediately either way. Code-size
        // observation inside the same tx is recorded, not assumed.
        // Measured: code still present inside the same tx (deletion, when it
        // applies at all under EIP-6780, lands at tx end). A proxy NOT created
        // in the killing tx keeps its code and only loses its balance.
        assertGt(address(freshProxy).code.length, 0);
        assertGt(address(freshImpl).code.length, 0);
        assertEq(alice.balance, aliceBefore + 1 ether); // funds swept to caller
        assertEq(address(freshProxy).balance, 0);
    }

    // ---------- V2 directed tests (finding A-D) ----------

    /// A: nested upgrade inside upgrade data. Outer upgrade targets implV2, its
    /// data delegatecalls back into upgradeToAndCall(inner). Both succeed, yet
    /// the FINAL slot is the inner target, not the outer target: "upgrade
    /// succeeded" does not imply "slot == outer target" at return. The outer
    /// frame also keeps writing per the outer logic's layout after the inner
    /// upgrade has already repointed the slot.
    function test_nestedUpgradeFinalSlotIsNotOuterTarget() public {
        LogicV2V2 inner = new LogicV2V2();
        _logic().setValue(42);
        vm.prank(owner);
        _logic()
            .upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.nestedUpgradeThenWrite, (address(inner), 777)));
        // Final slot is the INNER target; outer target implV2 is not installed.
        assertEq(proxy.implementation(), address(inner));
        assertTrue(proxy.implementation() != address(implV2));
        // Outer frame wrote `extra` (slot5, outer layout) after inner upgrade.
        assertEq(uint256(vm.load(address(proxy), bytes32(uint256(5)))), 777);
        assertEq(_logic().value(), 42);
        assertEq(_logic().owner(), owner);
    }

    /// A: two proxies pointing at the SAME logic instance each pass onlyProxy
    /// independently; upgrading one never touches the other's slot or storage.
    /// onlyProxy binds (proxy, logic) pairs, not the logic alone.
    function test_dualProxiesSameLogicAreIsolated() public {
        MiniProxyV2 proxyB = new MiniProxyV2(address(implV1), abi.encodeCall(LogicBaseV2.initialize, (alice)));
        _logic().setValue(11);
        LogicBaseV2(payable(address(proxyB))).setValue(22);
        // Upgrade proxy A (owner) to V2; proxy B still on V1 with its own state.
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV2), "");
        assertEq(proxy.implementation(), address(implV2));
        assertEq(proxyB.implementation(), address(implV1));
        assertEq(LogicBaseV2(payable(address(proxyB))).value(), 22);
        assertEq(LogicBaseV2(payable(address(proxyB))).owner(), alice);
        // B's owner upgrades B independently; A is unaffected. A's owner has no
        // authority over B despite both having pointed at the same logic.
        vm.prank(owner);
        vm.expectRevert(abi.encodeWithSelector(LogicBaseV2.NotOwner.selector, owner));
        LogicBaseV2(payable(address(proxyB))).upgradeToAndCall(address(implV2), "");
        vm.prank(alice);
        LogicBaseV2(payable(address(proxyB))).upgradeToAndCall(address(implV2), "");
        assertEq(proxyB.implementation(), address(implV2));
        assertEq(_logic().value(), 11);
        assertEq(_logic().owner(), owner);
    }

    /// B: correct UUID + no upgrade entry point. The upgrade TO it succeeds
    /// (UUID claim satisfied); afterwards no caller, owner included, can ever
    /// upgrade again because the selector does not exist.
    function test_correctUuidWithoutUpgradeEntryBricks() public {
        BrickedUUIDV2 bricked = new BrickedUUIDV2();
        assertEq(bricked.proxiableUUID(), IMPL_SLOT_V2); // claim is correct
        vm.prank(owner);
        _logic().upgradeToAndCall(address(bricked), ""); // succeeds
        assertEq(proxy.implementation(), address(bricked));
        assertEq(BrickedUUIDV2(address(proxy)).version(), 404);
        // Owner tries to upgrade back: selector absent, call reverts, slot stuck.
        vm.prank(owner);
        (bool ok,) = address(proxy).call(abi.encodeCall(LogicBaseV2.upgradeToAndCall, (address(implV1), bytes(""))));
        assertFalse(ok);
        assertEq(proxy.implementation(), address(bricked));
    }

    /// C: strictly increasing, gaps allowed. 1->3 succeeds directly; 3->2 is
    /// permanently dead; 3->3 (same version twice) also dead. Correct
    /// quantifier: at most once per version, not exactly once overall.
    function test_reinitializerVersionJump1To3Then2Dead() public {
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.migrate3, (30)));
        assertEq(_logic().initializedVersion(), 3);
        assertEq(LogicV2V2(payable(address(proxy))).extra(), 30);
        // Version 2 migration is now permanently unreachable, even via a fresh
        // upgrade round trip: the whole upgrade reverts atomically.
        vm.prank(owner);
        vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.migrate, (20)));
        assertEq(proxy.implementation(), address(implV2));
        assertEq(_logic().initializedVersion(), 3);
        // Same version again: also dead.
        vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
        LogicV2V2(payable(address(proxy))).migrate3(31);
    }

    /// C: 255 terminal in this mock's OZ 4.x uint8 semantics. The impl is born
    /// at 255 by constructor assignment (bypassing the modifier entirely);
    /// disableInitializers drives a proxy to 255, after which every lower
    /// reinitializer and initialize is dead. OZ 5.x (uint64) has no 255 cap:
    /// annotated in header, not modeled here.
    function test_version255TerminalUint8Semantics() public {
        assertEq(implV1.initializedVersion(), 255); // constructor-set, never initialized
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.disableInitializers, ()));
        assertEq(_logic().initializedVersion(), 255);
        vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
        LogicV2V2(payable(address(proxy))).migrateTo(254);
        vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
        _logic().initialize(alice);
        // Upgradeability itself is untouched by the initializer lock.
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV1), "");
        assertEq(proxy.implementation(), address(implV1));
    }

    /// C fuzz: from version 1, migrateTo(a) succeeds iff a > 1; then
    /// migrateTo(b) succeeds iff b > a. Strict increase is the whole rule.
    /// forge-config: default.fuzz.runs = 1000
    function testFuzz_reinitializerStrictlyIncreasing(uint8 a, uint8 b) public {
        a = uint8(bound(a, 2, 254));
        b = uint8(bound(b, 2, 254));
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.migrateTo, (a)));
        assertEq(_logic().initializedVersion(), a);
        if (b > a) {
            LogicV2V2(payable(address(proxy))).migrateTo(b);
            assertEq(_logic().initializedVersion(), b);
        } else {
            vm.expectRevert(LogicBaseV2.AlreadyInitialized.selector);
            LogicV2V2(payable(address(proxy))).migrateTo(b);
            assertEq(_logic().initializedVersion(), a);
        }
    }

    /// D: packed misalignment reads a NONZERO derived owner (mixed bytes), so
    /// the authorized subject changes rather than bricking to zero. The real
    /// owner is rejected; the derived address -- and only it -- can upgrade.
    /// Whoever controls that derived address controls the proxy; with
    /// attacker-writable adjacent bytes it could be crafted, here it is a
    /// deterministic function of the original slot0 word.
    function test_packedMisalignmentChangesAuthorizedSubject() public {
        EvilPackedV2 evil = new EvilPackedV2();
        vm.prank(owner);
        _logic().upgradeToAndCall(address(evil), "");
        assertEq(proxy.implementation(), address(evil));
        // slot0 word W = 1 | (0 << 8) | (owner << 16); evil owner at byte
        // offset 1 reads uint160(W >> 8) = uint160(owner << 8).
        address derived = address(uint160(uint256(uint160(owner)) << 8));
        address readOwner = EvilPackedV2(address(proxy)).owner();
        assertEq(readOwner, derived);
        assertTrue(readOwner != address(0)); // pollution is nonzero...
        assertTrue(readOwner != owner); // ...and is not the real owner
        // Real owner is now a stranger.
        vm.prank(owner);
        vm.expectRevert(abi.encodeWithSelector(EvilPackedV2.NotOwner.selector, owner));
        EvilPackedV2(address(proxy)).upgradeToAndCall(address(implV1), "");
        // The derived subject holds the authority (pranked here; in production
        // nobody may control its key, which is the practical brick).
        vm.prank(derived);
        EvilPackedV2(address(proxy)).upgradeToAndCall(address(implV1), "");
        assertEq(proxy.implementation(), address(implV1));
        assertEq(_logic().owner(), owner); // V1 layout reads the true owner again
    }

    /// D fuzz: for arbitrary nonzero owners, the packed-misaligned read is the
    /// exact derived address; when it is nonzero and distinct, authority has
    /// moved to it. (Owners whose shifted form truncates to zero or coincides
    /// are excluded by assumption and counted as the brick-to-zero subcase.)
    /// forge-config: default.fuzz.runs = 1000
    function testFuzz_packedMisalignmentDerivedOwner(address fuzzOwner) public {
        address derived = address(uint160(uint256(uint160(fuzzOwner)) << 8));
        vm.assume(fuzzOwner != address(0) && derived != address(0) && derived != fuzzOwner);
        LogicV1V2 impl = new LogicV1V2();
        MiniProxyV2 p = new MiniProxyV2(address(impl), abi.encodeCall(LogicBaseV2.initialize, (fuzzOwner)));
        EvilPackedV2 evil = new EvilPackedV2();
        vm.prank(fuzzOwner);
        LogicBaseV2(payable(address(p))).upgradeToAndCall(address(evil), "");
        assertEq(EvilPackedV2(address(p)).owner(), derived);
        vm.prank(fuzzOwner);
        vm.expectRevert(abi.encodeWithSelector(EvilPackedV2.NotOwner.selector, fuzzOwner));
        EvilPackedV2(address(p)).upgradeToAndCall(address(impl), "");
        vm.prank(derived);
        EvilPackedV2(address(p)).upgradeToAndCall(address(impl), "");
        assertEq(p.implementation(), address(impl));
    }

    /// D: EIP-6780 selfdestruct on a proxy NOT created in the killing tx (this
    /// proxy comes from setUp) sweeps the balance but leaves code, storage and
    /// the authorization chain intact. The owner can upgrade-repair the logic;
    /// the swept ETH does not come back.
    function test_selfdestructRepairByUpgradeBalanceNotRestored() public {
        _logic().setValue(42);
        vm.deal(address(proxy), 1 ether);
        uint256 aliceBefore = alice.balance;
        vm.prank(alice);
        LogicV1V2(payable(address(proxy))).kill();
        assertEq(alice.balance, aliceBefore + 1 ether); // funds swept
        assertEq(address(proxy).balance, 0);
        assertGt(address(proxy).code.length, 0); // code survives (not creation tx)
        assertEq(_logic().owner(), owner); // storage + authorization intact
        assertEq(_logic().value(), 42);
        // Repair path: owner upgrades to V2, everything works except the money.
        vm.prank(owner);
        _logic().upgradeToAndCall(address(implV2), abi.encodeCall(LogicV2V2.migrate, (7)));
        assertEq(proxy.implementation(), address(implV2));
        assertEq(LogicV2V2(payable(address(proxy))).version(), 2);
        assertEq(LogicV2V2(payable(address(proxy))).extra(), 7);
        assertEq(address(proxy).balance, 0); // swept funds are not restored
    }

    function testFuzz_nonOwnerNeverUpgrades(address attacker, bool toV2) public {
        vm.assume(attacker != owner);
        address target = toV2 ? address(implV2) : address(implV1);
        vm.prank(attacker);
        vm.expectRevert(abi.encodeWithSelector(LogicBaseV2.NotOwner.selector, attacker));
        _logic().upgradeToAndCall(target, "");
    }

    function testFuzz_valuePreservedAcrossUpgradeRoundTrip(uint256 v) public {
        _logic().setValue(v);
        vm.startPrank(owner);
        _logic().upgradeToAndCall(address(implV2), "");
        assertEq(_logic().value(), v);
        _logic().upgradeToAndCall(address(implV1), "");
        vm.stopPrank();
        assertEq(_logic().value(), v);
        assertEq(_logic().owner(), owner);
    }
}
