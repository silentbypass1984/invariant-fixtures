// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";

// V2 (revised after adversarial review): adds PriceConsumerV2 hardening switches +
// regression tests for finding A-D. V1 model/tests unchanged below.
// Chainlink-style price consumption, one file: MockAggregator (the
// latestRoundData 5-tuple) + MockSequencerUptimeFeed + PriceConsumer.
// Consumer checks, in order:
//   1. sequencer up (answer == 0) AND grace period elapsed since it
//      came back up: block.timestamp - startedAt > gracePeriod.
//      (== gracePeriod still reverts; boundary pinned by test.)
//   2. roundId != 0 and answeredInRound >= roundId (round complete).
//   3. updatedAt != 0, updatedAt <= now, now - updatedAt <= heartbeat.
//      (age == heartbeat passes; age == heartbeat + 1 reverts.)
//   4. answer > 0, and strictly inside (minAnswer, maxAnswer): hitting
//      the feed's circuit-breaker bounds means the real price is at or
//      beyond them and the printed answer is clipped, so == reverts.
//   5. normalize to 18 decimals; a positive answer that truncates to
//      zero after down-scaling (decimals > 18, tiny answer) reverts
//      instead of returning a zero price downstream.
// consume() additionally enforces an optional per-step deviation guard
// vs the last accepted price; validatedPrice() is the view twin
// without it. Two deliberate variant switches build counterexamples:
//   - cacheDecimals=true: feed decimals frozen at construction. If the
//     feed proxy upgrades and decimals change 8 -> 18 while the answer
//     numeric stays put, the consumer misprices by exactly 1e10.
//   - deviation guard with no guardian reset path used: after a
//     genuine crash past the threshold every consume() reverts
//     forever (the guard compares against a price that can never
//     update). resetLastPrice() is the escape hatch; without calling
//     it the freeze is permanent. Conversely, steps each under the
//     threshold walk the price arbitrarily far (salami): per-step
//     deviation bounds nothing cumulative.
// @dev Quantifier notes, stated before the tests so nobody over-reads:
//      - "Fresh" = updatedAt within heartbeat of THIS block. It says
//        nothing about the price being correct, only not-old. A fresh
//        manipulated answer passes every check here.
//      - answeredInRound >= roundId proves the round was answered, not
//        that the answer is the latest the network agreed on.
//      - The sequencer feed's own staleness is NOT checked (mirrors
//        common L2 practice): an uptime feed frozen at "up" with an
//        ancient startedAt passes. Pinned by test as a known gap.
//      - min/max breaker bounds are raw-answer units (feed decimals),
//        heartbeat/grace are seconds; mixing units is a config bug
//        this fixture cannot detect.

contract MockAggregator {
    uint8 public decimals;
    uint80 public roundId;
    int256 public answer;
    uint256 public startedAt;
    uint256 public updatedAt;
    uint80 public answeredInRound;

    constructor(uint8 decimals_) {
        decimals = decimals_;
    }

    function setDecimals(uint8 decimals_) external {
        decimals = decimals_;
    }

    function setRound(uint80 roundId_, int256 answer_, uint256 startedAt_, uint256 updatedAt_, uint80 answeredInRound_)
        external
    {
        roundId = roundId_;
        answer = answer_;
        startedAt = startedAt_;
        updatedAt = updatedAt_;
        answeredInRound = answeredInRound_;
    }

    function latestRoundData() external view returns (uint80, int256, uint256, uint256, uint80) {
        return (roundId, answer, startedAt, updatedAt, answeredInRound);
    }
}

contract PriceConsumer {
    MockAggregator public immutable feed;
    MockAggregator public immutable sequencerFeed; // address(0) disables
    uint256 public immutable heartbeat;
    int256 public immutable minAnswer;
    int256 public immutable maxAnswer;
    uint256 public immutable gracePeriod;
    uint256 public immutable maxDeviationBps; // 0 disables deviation guard
    bool public immutable cacheDecimals;
    uint8 public immutable cachedDecimals;
    address public immutable guardian;

    uint256 public lastAcceptedPrice; // 18-dec normalized, 0 = none yet

    error SequencerDown();
    error GracePeriodNotOver();
    error IncompleteRound();
    error StalePrice();
    error FuturePrice();
    error NonPositivePrice();
    error CircuitBreaker();
    error ZeroNormalized();
    error DeviationTooLarge();
    error NotGuardian();

    constructor(
        MockAggregator feed_,
        MockAggregator sequencerFeed_,
        uint256 heartbeat_,
        int256 minAnswer_,
        int256 maxAnswer_,
        uint256 gracePeriod_,
        uint256 maxDeviationBps_,
        bool cacheDecimals_,
        address guardian_
    ) {
        feed = feed_;
        sequencerFeed = sequencerFeed_;
        heartbeat = heartbeat_;
        minAnswer = minAnswer_;
        maxAnswer = maxAnswer_;
        gracePeriod = gracePeriod_;
        maxDeviationBps = maxDeviationBps_;
        cacheDecimals = cacheDecimals_;
        cachedDecimals = feed_.decimals();
        guardian = guardian_;
    }

    function _checkSequencer() internal view {
        if (address(sequencerFeed) == address(0)) return;
        (, int256 seqAnswer, uint256 seqStartedAt,,) = sequencerFeed.latestRoundData();
        if (seqAnswer != 0) revert SequencerDown();
        if (block.timestamp - seqStartedAt <= gracePeriod) revert GracePeriodNotOver();
    }

    function validatedPrice() public view virtual returns (uint256) {
        _checkSequencer();
        (uint80 roundId, int256 answer,, uint256 updatedAt, uint80 answeredInRound) = feed.latestRoundData();
        if (roundId == 0 || answeredInRound < roundId) revert IncompleteRound();
        if (updatedAt == 0) revert StalePrice();
        if (updatedAt > block.timestamp) revert FuturePrice();
        if (block.timestamp - updatedAt > heartbeat) revert StalePrice();
        if (answer <= 0) revert NonPositivePrice();
        if (answer <= minAnswer || answer >= maxAnswer) revert CircuitBreaker();
        uint8 d = cacheDecimals ? cachedDecimals : feed.decimals();
        uint256 price;
        if (d < 18) {
            price = uint256(answer) * 10 ** (18 - d);
        } else if (d > 18) {
            price = uint256(answer) / 10 ** (d - 18);
        } else {
            price = uint256(answer);
        }
        if (price == 0) revert ZeroNormalized();
        return price;
    }

    function consume() external virtual returns (uint256 price) {
        return _consume();
    }

    function _consume() internal returns (uint256 price) {
        price = validatedPrice();
        if (maxDeviationBps != 0 && lastAcceptedPrice != 0) {
            uint256 diff = price > lastAcceptedPrice ? price - lastAcceptedPrice : lastAcceptedPrice - price;
            if (diff * 10_000 > lastAcceptedPrice * maxDeviationBps) revert DeviationTooLarge();
        }
        lastAcceptedPrice = price;
    }

    function resetLastPrice() external {
        if (msg.sender != guardian) revert NotGuardian();
        lastAcceptedPrice = 0;
    }
}

// Handler: random feed/sequencer states + warps, then consume().
// Mirror-computes validity from the raw mock state and asserts the
// equivalence success <=> all-conditions-valid, price == normalized.
// Deviation guard disabled here (unit-tested separately) so random
// jumps do not mask the five base checks.
contract OracleHandler is Test {
    MockAggregator public feed;
    MockAggregator public seq;
    PriceConsumer public consumer;

    uint256 public consumeCalls;
    uint256 public successes;
    uint256 public reverts;
    uint256 public violations;
    uint256 public ghostLastPrice;

    uint256 internal constant HEARTBEAT = 3600;
    uint256 internal constant GRACE = 3600;
    int256 internal constant MIN_A = 1e8; // $1 at 8 decimals
    int256 internal constant MAX_A = 100_000e8; // $100k

    constructor() {
        vm.warp(1_700_000_000);
        feed = new MockAggregator(8);
        seq = new MockAggregator(0);
        consumer = new PriceConsumer(feed, seq, HEARTBEAT, MIN_A, MAX_A, GRACE, 0, false, address(this));
        feed.setRound(1, 2000e8, block.timestamp, block.timestamp, 1);
        seq.setRound(1, 0, block.timestamp - GRACE - 1, block.timestamp, 1);
    }

    function setAnswer(int256 a) external {
        a = bound(a, -1000e8, 200_000e8);
        feed.setRound(feed.roundId(), a, feed.startedAt(), feed.updatedAt(), feed.answeredInRound());
    }

    function setAge(uint256 age) external {
        age = bound(age, 0, 3 * HEARTBEAT);
        uint256 upd = age > block.timestamp ? 0 : block.timestamp - age;
        feed.setRound(feed.roundId(), feed.answer(), feed.startedAt(), upd, feed.answeredInRound());
    }

    function setFuture(uint256 ahead) external {
        ahead = bound(ahead, 1, 7200);
        feed.setRound(feed.roundId(), feed.answer(), feed.startedAt(), block.timestamp + ahead, feed.answeredInRound());
    }

    function setRounds(uint80 roundId, uint80 answeredInRound) external {
        roundId = uint80(bound(roundId, 0, 5));
        answeredInRound = uint80(bound(answeredInRound, 0, 6));
        feed.setRound(roundId, feed.answer(), feed.startedAt(), feed.updatedAt(), answeredInRound);
    }

    function setSequencer(int256 seqAnswer, uint256 upFor) external {
        seqAnswer = bound(seqAnswer, 0, 1);
        upFor = bound(upFor, 0, 3 * GRACE);
        uint256 started = upFor > block.timestamp ? 0 : block.timestamp - upFor;
        seq.setRound(1, seqAnswer, started, block.timestamp, 1);
    }

    function warp(uint256 dt) external {
        dt = bound(dt, 0, 7200);
        vm.warp(block.timestamp + dt);
    }

    function _expectedValid() internal view returns (bool valid, uint256 price) {
        (, int256 seqAnswer, uint256 seqStartedAt,,) = seq.latestRoundData();
        if (seqAnswer != 0) return (false, 0);
        if (block.timestamp - seqStartedAt <= GRACE) return (false, 0);
        (uint80 roundId, int256 answer,, uint256 updatedAt, uint80 answeredInRound) = feed.latestRoundData();
        if (roundId == 0 || answeredInRound < roundId) return (false, 0);
        if (updatedAt == 0 || updatedAt > block.timestamp) return (false, 0);
        if (block.timestamp - updatedAt > HEARTBEAT) return (false, 0);
        if (answer <= 0) return (false, 0);
        if (answer <= MIN_A || answer >= MAX_A) return (false, 0);
        return (true, uint256(answer) * 1e10);
    }

    function consume() external {
        (bool valid, uint256 expected) = _expectedValid();
        consumeCalls++;
        try consumer.consume() returns (uint256 price) {
            successes++;
            if (!valid || price != expected) violations++;
            ghostLastPrice = price;
        } catch {
            reverts++;
            if (valid) violations++;
        }
    }
}

contract OracleInvariantTest is StdInvariant, Test {
    MockAggregator feed;
    MockAggregator seq;
    PriceConsumer consumer;
    OracleHandler handler;

    uint256 constant HEARTBEAT = 3600;
    uint256 constant GRACE = 3600;
    address guardian = address(0x6A12D);

    function setUp() public {
        vm.warp(1_700_000_000);
        feed = new MockAggregator(8);
        seq = new MockAggregator(0);
        consumer = new PriceConsumer(feed, seq, HEARTBEAT, 1e8, 100_000e8, GRACE, 0, false, guardian);
        feed.setRound(10, 2000e8, block.timestamp, block.timestamp, 10);
        seq.setRound(1, 0, block.timestamp - GRACE - 1, block.timestamp, 1);

        handler = new OracleHandler();
        targetContract(address(handler));
    }

    // ---------- invariants (handler ghost equivalence) ----------

    function invariant_successIffAllChecksValid() public view {
        assertEq(handler.violations(), 0);
    }

    function invariant_callsPartition() public view {
        assertEq(handler.successes() + handler.reverts(), handler.consumeCalls());
    }

    function invariant_lastAcceptedMatchesGhost() public view {
        if (handler.successes() > 0) {
            assertEq(handler.consumer().lastAcceptedPrice(), handler.ghostLastPrice());
        }
    }

    // ---------- unit: freshness boundaries ----------

    function test_staleBoundary_ageEqualsHeartbeatPasses_plusOneReverts() public {
        feed.setRound(10, 2000e8, block.timestamp - HEARTBEAT, block.timestamp - HEARTBEAT, 10);
        assertEq(consumer.validatedPrice(), 2000e18);
        feed.setRound(10, 2000e8, block.timestamp - HEARTBEAT - 1, block.timestamp - HEARTBEAT - 1, 10);
        vm.expectRevert(PriceConsumer.StalePrice.selector);
        consumer.validatedPrice();
    }

    function test_updatedAtZeroAndFutureRevert() public {
        feed.setRound(10, 2000e8, 0, 0, 10);
        vm.expectRevert(PriceConsumer.StalePrice.selector);
        consumer.validatedPrice();
        // Future updatedAt: naive `now - updatedAt > heartbeat` would
        // underflow-revert opaquely (or pass unchecked); explicit here.
        feed.setRound(10, 2000e8, block.timestamp + 1, block.timestamp + 1, 10);
        vm.expectRevert(PriceConsumer.FuturePrice.selector);
        consumer.validatedPrice();
    }

    function test_heartbeatZero_onlySameBlockPasses() public {
        PriceConsumer strict = new PriceConsumer(feed, seq, 0, 1e8, 100_000e8, GRACE, 0, false, guardian);
        assertEq(strict.validatedPrice(), 2000e18);
        vm.warp(block.timestamp + 1);
        vm.expectRevert(PriceConsumer.StalePrice.selector);
        strict.validatedPrice();
    }

    // ---------- unit: round completeness / sign / breaker ----------

    function test_incompleteRound_freshPriceStillReverts() public {
        // answeredInRound < roundId with a brand-new updatedAt: the
        // answer belongs to an older round than the latest opened one.
        feed.setRound(11, 2000e8, block.timestamp, block.timestamp, 10);
        vm.expectRevert(PriceConsumer.IncompleteRound.selector);
        consumer.validatedPrice();
        feed.setRound(0, 2000e8, block.timestamp, block.timestamp, 0);
        vm.expectRevert(PriceConsumer.IncompleteRound.selector);
        consumer.validatedPrice();
        // answeredInRound > roundId is accepted (>=, not ==).
        feed.setRound(10, 2000e8, block.timestamp, block.timestamp, 11);
        assertEq(consumer.validatedPrice(), 2000e18);
    }

    function test_nonPositiveAndBreakerBounds() public {
        feed.setRound(10, 0, block.timestamp, block.timestamp, 10);
        vm.expectRevert(PriceConsumer.NonPositivePrice.selector);
        consumer.validatedPrice();
        feed.setRound(10, -1, block.timestamp, block.timestamp, 10);
        vm.expectRevert(PriceConsumer.NonPositivePrice.selector);
        consumer.validatedPrice();
        // Exactly at min/max = clipped print, real price beyond: revert.
        feed.setRound(10, 1e8, block.timestamp, block.timestamp, 10);
        vm.expectRevert(PriceConsumer.CircuitBreaker.selector);
        consumer.validatedPrice();
        feed.setRound(10, 100_000e8, block.timestamp, block.timestamp, 10);
        vm.expectRevert(PriceConsumer.CircuitBreaker.selector);
        consumer.validatedPrice();
        feed.setRound(10, 1e8 + 1, block.timestamp, block.timestamp, 10);
        assertEq(consumer.validatedPrice(), (1e8 + 1) * 1e10);
    }

    // ---------- unit: decimals normalization ----------

    function _consumerFor(uint8 d, int256 minA, int256 maxA) internal returns (PriceConsumer) {
        MockAggregator f = new MockAggregator(d);
        f.setRound(1, 0, block.timestamp, block.timestamp, 1);
        return new PriceConsumer(f, MockAggregator(address(0)), HEARTBEAT, minA, maxA, 0, 0, false, guardian);
    }

    function test_decimalsNormalization_exactAndDust() public {
        // 8 -> 18 exact upscale.
        assertEq(consumer.validatedPrice(), 2000e18);
        // 18 identity.
        PriceConsumer c18 = _consumerFor(18, 1, type(int256).max / 2);
        c18.feed().setRound(1, 2000e18, block.timestamp, block.timestamp, 1);
        assertEq(c18.validatedPrice(), 2000e18);
        // 0 decimals: whole dollars upscale exactly.
        PriceConsumer c0 = _consumerFor(0, 0, 1_000_000);
        c0.feed().setRound(1, 2000, block.timestamp, block.timestamp, 1);
        assertEq(c0.validatedPrice(), 2000e18);
        // 20 decimals: downscale truncates dust, floor not round.
        PriceConsumer c20 = _consumerFor(20, 0, type(int256).max / 2);
        c20.feed().setRound(1, 2000e20 + 99, block.timestamp, block.timestamp, 1);
        assertEq(c20.validatedPrice(), 2000e18); // 99 wei of dust dropped
        // Positive answer truncating to zero must revert, not return 0.
        c20.feed().setRound(1, 99, block.timestamp, block.timestamp, 1);
        vm.expectRevert(PriceConsumer.ZeroNormalized.selector);
        c20.validatedPrice();
    }

    function test_cachedDecimals_feedUpgradeMisprices1e10() public {
        PriceConsumer cached =
            new PriceConsumer(feed, seq, HEARTBEAT, 1, type(int256).max / 2, GRACE, 0, true, guardian);
        PriceConsumer live = new PriceConsumer(feed, seq, HEARTBEAT, 1, type(int256).max / 2, GRACE, 0, false, guardian);
        assertEq(cached.validatedPrice(), 2000e18);
        // Feed proxy upgrades: decimals 8 -> 18, answer numeric rescaled
        // to the new unit ($2000 = 2000e18 raw). Live reader is exact;
        // cached reader upscales again: $2000 becomes $2e13, factor 1e10.
        feed.setDecimals(18);
        feed.setRound(11, 2000e18, block.timestamp, block.timestamp, 11);
        assertEq(live.validatedPrice(), 2000e18);
        assertEq(cached.validatedPrice(), 2000e18 * 1e10);
    }

    // ---------- unit: sequencer + grace ----------

    function test_sequencerDownAndGraceBoundary() public {
        seq.setRound(2, 1, block.timestamp, block.timestamp, 2);
        vm.expectRevert(PriceConsumer.SequencerDown.selector);
        consumer.validatedPrice();
        // Back up, but grace not over: == gracePeriod still reverts.
        seq.setRound(3, 0, block.timestamp - GRACE, block.timestamp, 3);
        vm.expectRevert(PriceConsumer.GracePeriodNotOver.selector);
        consumer.validatedPrice();
        seq.setRound(3, 0, block.timestamp - GRACE - 1, block.timestamp, 3);
        assertEq(consumer.validatedPrice(), 2000e18);
    }

    function test_sequencerFeedItselfStale_stillPasses_knownGap() public {
        // Uptime feed frozen at "up" since long ago, updatedAt ancient:
        // no staleness check on the sequencer feed itself (common L2
        // practice). If it froze during an outage, consumer never knows.
        seq.setRound(1, 0, block.timestamp - 365 days, block.timestamp - 365 days, 1);
        assertEq(consumer.validatedPrice(), 2000e18);
    }

    // ---------- unit: deviation guard ----------

    function _deviationConsumer() internal returns (PriceConsumer) {
        // 10% max per-step deviation, no sequencer, wide breaker.
        return new PriceConsumer(
            feed, MockAggregator(address(0)), HEARTBEAT, 1, type(int256).max / 2, 0, 1000, false, guardian
        );
    }

    function test_deviationGuard_crashFreezeAndGuardianReset() public {
        PriceConsumer c = _deviationConsumer();
        assertEq(c.consume(), 2000e18);
        // Genuine crash to $1000 (-50%): guard reverts, and keeps
        // reverting forever because lastAcceptedPrice can never move.
        feed.setRound(11, 1000e8, block.timestamp, block.timestamp, 11);
        vm.expectRevert(PriceConsumer.DeviationTooLarge.selector);
        c.consume();
        vm.warp(block.timestamp + 1 days);
        feed.setRound(12, 1000e8, block.timestamp, block.timestamp, 12);
        vm.expectRevert(PriceConsumer.DeviationTooLarge.selector);
        c.consume();
        // Escape hatch is guardian-only.
        vm.expectRevert(PriceConsumer.NotGuardian.selector);
        c.resetLastPrice();
        vm.prank(guardian);
        c.resetLastPrice();
        assertEq(c.consume(), 1000e18);
    }

    function test_deviationGuard_salamiStepsWalkArbitrarilyFar() public {
        PriceConsumer c = _deviationConsumer();
        assertEq(c.consume(), 2000e18);
        // Each step -9% (inside 10% guard): 20 steps take $2000 to
        // ~$303. Per-step bound, zero cumulative bound.
        uint256 price = 2000e8;
        for (uint256 i = 0; i < 20; i++) {
            price = price * 91 / 100;
            feed.setRound(uint80(11 + i), int256(price), block.timestamp, block.timestamp, uint80(11 + i));
            c.consume();
        }
        assertLt(c.lastAcceptedPrice(), 400e18);
    }

    function test_deviationBoundary_exactlyAtThresholdPasses() public {
        PriceConsumer c = _deviationConsumer();
        assertEq(c.consume(), 2000e18);
        feed.setRound(11, 2200e8, block.timestamp, block.timestamp, 11); // exactly +10%
        assertEq(c.consume(), 2200e18);
        feed.setRound(12, 2421e8, block.timestamp, block.timestamp, 12); // +10.04..%
        vm.expectRevert(PriceConsumer.DeviationTooLarge.selector);
        c.consume();
    }

    // ---------- fuzz ----------

    function testFuzz_normalizationExact(uint8 d, uint256 raw) public {
        d = uint8(bound(d, 0, 24));
        raw = bound(raw, 1, 1e30);
        PriceConsumer c = _consumerFor(d, 0, type(int256).max / 2);
        c.feed().setRound(1, int256(raw), block.timestamp, block.timestamp, 1);
        uint256 expected = d < 18 ? raw * 10 ** (18 - d) : d > 18 ? raw / 10 ** (d - 18) : raw;
        if (expected == 0) {
            vm.expectRevert(PriceConsumer.ZeroNormalized.selector);
            c.validatedPrice();
        } else {
            assertEq(c.validatedPrice(), expected);
        }
    }

    function testFuzz_stalenessBoundary(uint256 age) public {
        age = bound(age, 0, 2 * HEARTBEAT);
        feed.setRound(10, 2000e8, block.timestamp - age, block.timestamp - age, 10);
        if (age <= HEARTBEAT) {
            assertEq(consumer.validatedPrice(), 2000e18);
        } else {
            vm.expectRevert(PriceConsumer.StalePrice.selector);
            consumer.validatedPrice();
        }
    }
}

// ================= V2 patch (review finding A-D) =================
// A: phaseId is encoded in the high bits of roundId
//    (roundId = phaseId << 64 | aggregatorRoundId). The V1 checks
//    compare composite ids, so a NEW phase (new aggregator) serving
//    an OLDER updatedAt passes everything: time regresses across the
//    phase boundary. Fix pinned here: consumer-side monotonic
//    updatedAt (state, so consume()-only; the view cannot enforce).
//    Also: composite roundId != 0 does not prove aggregator round
//    != 0 -- (phase 2, round 0) passes V1.
// B: deviation guard is path-dependent, not price-dependent:
//    100 -> 90 (consumed) -> 100 freezes, although the price fully
//    recovered; 100 -> 90 (not consumed) -> 100 passes. Same final
//    price, opposite outcome. Same-price repeats do not advance the
//    ratchet. Per-round-once would not remove cross-round path
//    dependence either (finding); guardian reset remains the exit.
// C: grace checks sequencer recovery time, not quote time: a quote
//    printed BEFORE the outage/recovery still passes once grace
//    elapses. Fix pinned: updatedAt > seqStartedAt + gracePeriod
//    (strict; == still reverts, mirroring the grace boundary).
// D: live decimals + answer update in two steps has a mispriced
//    intermediate state either order (1e-10 under or 1e10 over).
//    Zero-normalization is a liveness fault, not a safety one:
//    d > 18 and answer < 10^(d-18) reverts forever -- guardian
//    reset and warping do not help; only the feed printing a
//    larger answer does.
contract PriceConsumerV2 is PriceConsumer {
    bool public immutable requireMonotonicUpdatedAt;
    bool public immutable requirePostGraceQuote;
    uint256 public lastSeenUpdatedAt;

    error UpdatedAtRegressed();
    error PreRecoveryQuote();

    constructor(
        MockAggregator feed_,
        MockAggregator sequencerFeed_,
        uint256 heartbeat_,
        int256 minAnswer_,
        int256 maxAnswer_,
        uint256 gracePeriod_,
        uint256 maxDeviationBps_,
        bool cacheDecimals_,
        address guardian_,
        bool requireMonotonicUpdatedAt_,
        bool requirePostGraceQuote_
    )
        PriceConsumer(
            feed_, sequencerFeed_, heartbeat_, minAnswer_, maxAnswer_, gracePeriod_, maxDeviationBps_, cacheDecimals_, guardian_
        )
    {
        requireMonotonicUpdatedAt = requireMonotonicUpdatedAt_;
        requirePostGraceQuote = requirePostGraceQuote_;
    }

    function validatedPrice() public view override returns (uint256) {
        uint256 price = super.validatedPrice();
        if (requirePostGraceQuote && address(sequencerFeed) != address(0)) {
            (,, uint256 seqStartedAt,,) = sequencerFeed.latestRoundData();
            (,,, uint256 updatedAt,) = feed.latestRoundData();
            if (updatedAt <= seqStartedAt + gracePeriod) revert PreRecoveryQuote();
        }
        return price;
    }

    function consume() external override returns (uint256 price) {
        (,,, uint256 updatedAt,) = feed.latestRoundData();
        if (requireMonotonicUpdatedAt && updatedAt < lastSeenUpdatedAt) revert UpdatedAtRegressed();
        price = _consume();
        if (updatedAt > lastSeenUpdatedAt) lastSeenUpdatedAt = updatedAt;
    }
}

contract OracleV2PatchTest is Test {
    MockAggregator feed;
    MockAggregator seq;
    address guardian = address(0x6A12D);
    uint256 constant HEARTBEAT = 7200;
    uint256 constant GRACE = 3600;

    function setUp() public {
        vm.warp(1_700_000_000);
        feed = new MockAggregator(8);
        seq = new MockAggregator(0);
        feed.setRound(10, 2000e8, block.timestamp, block.timestamp, 10);
        seq.setRound(1, 0, block.timestamp - GRACE - 1, block.timestamp, 1);
    }

    function _v2(bool monotonic, bool postGrace, uint256 deviationBps) internal returns (PriceConsumerV2) {
        return new PriceConsumerV2(
            feed, seq, HEARTBEAT, 1, type(int256).max / 2, GRACE, deviationBps, false, guardian, monotonic, postGrace
        );
    }

    function _phase(uint64 phaseId, uint64 aggRound) internal pure returns (uint80) {
        return (uint80(phaseId) << 64) | uint80(aggRound);
    }

    // ---- A: cross-phase time regression ----
    function testA_crossPhaseOlderQuotePassesV1_revertsMonotonicV2() public {
        PriceConsumer v1 = new PriceConsumer(feed, seq, HEARTBEAT, 1, type(int256).max / 2, GRACE, 0, false, guardian);
        PriceConsumerV2 v2 = _v2(true, false, 0);
        uint256 t0 = block.timestamp;
        // Phase 1, round 500, fresh quote consumed by both.
        feed.setRound(_phase(1, 500), 2000e8, t0, t0, _phase(1, 500));
        assertEq(v1.consume(), 2000e18);
        assertEq(v2.consume(), 2000e18);
        // Phase rolls to a new aggregator whose latest quote is OLDER
        // (t0 - 1800, still inside heartbeat). Composite id is larger,
        // answeredInRound == roundId: every V1 check passes.
        vm.warp(t0 + 60);
        feed.setRound(_phase(2, 1), 1900e8, t0 - 1800, t0 - 1800, _phase(2, 1));
        assertEq(v1.consume(), 1900e18); // time regressed, accepted
        vm.expectRevert(PriceConsumerV2.UpdatedAtRegressed.selector);
        v2.consume();
        // Equal updatedAt is not a regression; newer passes and moves
        // the watermark.
        feed.setRound(_phase(2, 2), 1950e8, t0, t0, _phase(2, 2));
        assertEq(v2.consume(), 1950e18);
        feed.setRound(_phase(2, 3), 1960e8, t0 + 30, t0 + 30, _phase(2, 3));
        assertEq(v2.consume(), 1960e18);
        assertEq(v2.lastSeenUpdatedAt(), t0 + 30);
    }

    function testA_compositeNonzero_aggregatorRoundZeroPassesV1() public {
        PriceConsumer v1 = new PriceConsumer(feed, seq, HEARTBEAT, 1, type(int256).max / 2, GRACE, 0, false, guardian);
        // phase 2, aggregator round 0: composite != 0, round == 0.
        feed.setRound(_phase(2, 0), 2000e8, block.timestamp, block.timestamp, _phase(2, 0));
        assertEq(v1.validatedPrice(), 2000e18);
    }

    function testFuzzA_anyRegressionRevertsMonotonic(uint256 regressBy) public {
        regressBy = bound(regressBy, 1, HEARTBEAT - 120);
        PriceConsumerV2 v2 = _v2(true, false, 0);
        uint256 t0 = block.timestamp;
        feed.setRound(_phase(1, 7), 2000e8, t0, t0, _phase(1, 7));
        v2.consume();
        vm.warp(t0 + 60);
        feed.setRound(_phase(2, 1), 2000e8, t0 - regressBy, t0 - regressBy, _phase(2, 1));
        vm.expectRevert(PriceConsumerV2.UpdatedAtRegressed.selector);
        v2.consume();
    }

    // ---- B: 100 -> 90 -> 100 path dependence ----
    function _deviationV2() internal returns (PriceConsumerV2) {
        // No sequencer needed for the guard paths; keep seq up/old.
        return _v2(false, false, 1000); // 10%
    }

    function testB_recoveredPriceFrozenIfDipConsumed() public {
        PriceConsumerV2 c = _deviationV2();
        feed.setRound(1, 100e8, block.timestamp, block.timestamp, 1);
        assertEq(c.consume(), 100e18);
        feed.setRound(2, 90e8, block.timestamp, block.timestamp, 2); // exactly -10%
        assertEq(c.consume(), 90e18);
        // Price fully recovers to 100, but vs the 90 baseline that is
        // +11.1% > guard: frozen at the recovered price, repeatedly.
        feed.setRound(3, 100e8, block.timestamp, block.timestamp, 3);
        vm.expectRevert(PriceConsumer.DeviationTooLarge.selector);
        c.consume();
        vm.warp(block.timestamp + 1 days);
        feed.setRound(4, 100e8, block.timestamp, block.timestamp, 4);
        vm.expectRevert(PriceConsumer.DeviationTooLarge.selector);
        c.consume();
        // Same-price repeats do not advance the ratchet either.
        feed.setRound(5, 90e8, block.timestamp, block.timestamp, 5);
        assertEq(c.consume(), 90e18);
        feed.setRound(6, 100e8, block.timestamp, block.timestamp, 6);
        vm.expectRevert(PriceConsumer.DeviationTooLarge.selector);
        c.consume();
        // Only guardian reset exits.
        vm.prank(guardian);
        c.resetLastPrice();
        assertEq(c.consume(), 100e18);
    }

    function testB_sameFinalPricePassesIfDipNotConsumed() public {
        PriceConsumerV2 c = _deviationV2();
        feed.setRound(1, 100e8, block.timestamp, block.timestamp, 1);
        assertEq(c.consume(), 100e18);
        // Dip to 90 happens but nobody consumes it; baseline stays 100.
        feed.setRound(2, 90e8, block.timestamp, block.timestamp, 2);
        feed.setRound(3, 100e8, block.timestamp, block.timestamp, 3);
        assertEq(c.consume(), 100e18); // identical endpoint, opposite outcome
    }

    // ---- C: pre-recovery quote after grace ----
    function testC_preRecoveryQuotePassesV1_revertsPostGraceV2() public {
        uint256 tUp = block.timestamp;
        // Sequencer came back up at tUp; quote was printed 600s BEFORE
        // recovery (during the outage).
        seq.setRound(2, 0, tUp, tUp, 2);
        feed.setRound(10, 2000e8, tUp - 600, tUp - 600, 10);
        PriceConsumer v1 = new PriceConsumer(feed, seq, HEARTBEAT, 1, type(int256).max / 2, GRACE, 0, false, guardian);
        PriceConsumerV2 v2 = _v2(false, true, 0);
        // Grace elapses; heartbeat (7200) still covers the old quote.
        vm.warp(tUp + GRACE + 1);
        assertEq(v1.validatedPrice(), 2000e18); // pre-recovery quote accepted
        vm.expectRevert(PriceConsumerV2.PreRecoveryQuote.selector);
        v2.validatedPrice();
        // Boundary: updatedAt == startedAt + grace still reverts (strict >).
        feed.setRound(11, 2000e8, tUp + GRACE, tUp + GRACE, 11);
        vm.expectRevert(PriceConsumerV2.PreRecoveryQuote.selector);
        v2.validatedPrice();
        // First post-grace quote passes.
        feed.setRound(12, 2000e8, tUp + GRACE + 1, tUp + GRACE + 1, 12);
        assertEq(v2.validatedPrice(), 2000e18);
    }

    // ---- D: decimals stepwise + zero truncation liveness ----
    function testD_decimalsFirstIntermediateUnderprices1e10() public {
        PriceConsumerV2 c = _v2(false, false, 0);
        assertEq(c.validatedPrice(), 2000e18);
        // Step 1: decimals 8 -> 18, answer not yet rescaled.
        feed.setDecimals(18);
        assertEq(c.validatedPrice(), 2000e8); // $2000 read as $0.0000002, 1e10 under
        // Step 2: answer rescaled, correct again.
        feed.setRound(11, 2000e18, block.timestamp, block.timestamp, 11);
        assertEq(c.validatedPrice(), 2000e18);
    }

    function testD_answerFirstIntermediateOverprices1e10() public {
        PriceConsumerV2 c = _v2(false, false, 0);
        assertEq(c.validatedPrice(), 2000e18);
        // Step 1: answer rescaled to 18-dec units, decimals still 8.
        feed.setRound(11, 2000e18, block.timestamp, block.timestamp, 11);
        assertEq(c.validatedPrice(), 2000e18 * 1e10);
        // Step 2: decimals catch up.
        feed.setDecimals(18);
        assertEq(c.validatedPrice(), 2000e18);
    }

    function testD_zeroTruncationPermanent_guardianAndWarpUseless() public {
        feed.setDecimals(24);
        PriceConsumerV2 c = _v2(false, false, 1000);
        // answer < 10^(24-18) = 1e6 truncates to zero normalized.
        feed.setRound(10, 999_999, block.timestamp, block.timestamp, 10);
        vm.expectRevert(PriceConsumer.ZeroNormalized.selector);
        c.consume();
        // Guardian reset does not help: the fault is in normalization,
        // not the deviation baseline.
        vm.prank(guardian);
        c.resetLastPrice();
        vm.expectRevert(PriceConsumer.ZeroNormalized.selector);
        c.consume();
        // Neither does time.
        vm.warp(block.timestamp + 30 days);
        feed.setRound(11, 999_999, block.timestamp, block.timestamp, 11);
        vm.expectRevert(PriceConsumer.ZeroNormalized.selector);
        c.consume();
        // Only the feed printing >= 1e6 raw recovers liveness (price 1 wei).
        feed.setRound(12, 1e6, block.timestamp, block.timestamp, 12);
        assertEq(c.consume(), 1);
    }

    function testFuzzD_zeroTruncationThresholdExact(uint256 raw) public {
        raw = bound(raw, 1, 2e6);
        feed.setDecimals(24);
        // minAnswer 0 so raw == 1 reaches normalization, not the breaker.
        PriceConsumerV2 c =
            new PriceConsumerV2(feed, seq, HEARTBEAT, 0, type(int256).max / 2, GRACE, 0, false, guardian, false, false);
        feed.setRound(10, int256(raw), block.timestamp, block.timestamp, 10);
        if (raw < 1e6) {
            vm.expectRevert(PriceConsumer.ZeroNormalized.selector);
            c.validatedPrice();
        } else {
            assertEq(c.validatedPrice(), raw / 1e6);
        }
    }
}
