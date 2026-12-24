# invariant-fixtures

Foundry invariant and fuzz fixtures for DeFi state machines — lending, AMMs,
staking, bridges, restaking, account abstraction. Each fixture is a single
self-contained file: mocks injected, the only import is forge-std, ghost
variables reconciled against real balances, and counterexamples pinned as
directed regression tests.

Fixtures model protocol semantics with mocks; they are not audits of the
production codebases they are modeled on. Where a mock diverges from
production (rounding width, omitted hooks, simplified tick math), the file
header says so.

## Method

- State the invariant as an accounting identity first (assets in = assets
  out + claims outstanding), then make the handler try to break it.
- Single-call safety is not sequence safety. Several fixtures exist because
  a statement that holds for one victim, one liquidation, or one signature
  fails over an arbitrary sequence; the directed tests pin the exact
  sequence and the sharp threshold.
- Bounds are measured, not padded: no `+1 wei` slack unless the slack itself
  is the finding, and anti-idle checks keep handlers from passing vacuously.

## Highlights

- **ERC-4626 inflation** (`ERC4626Inflation`): repeated zero-share deposits
  turn a seed donation profitable at exactly `U >= D + 2` (cumulative
  zero-mint deposits vs. donation), at any virtual-share offset. The offset
  raises the victim count required; it does not close the channel.
- **Multisig** (`Multisig`): pre-signed approvals resurrect below the
  original threshold after an owner is removed and re-added — signatures
  bind the transaction, not the configuration. A configuration epoch in the
  signed payload closes it; both modes are tested.
- **Vote escrow** (`VoteEscrow`): a capped checkpoint walk breaks supply
  reconciliation only when `MAXTIME` exceeds the step cap. At
  `MAXTIME = 208 < 255` the identity holds with a one-week lag; a 300-week
  variant breaks it. Measured, not assumed.

## Modules

| File | Surface | Tests |
| --- | --- | ---: |
| `ERC4626Inflation` | First-depositor donation attack, virtual-share offset | 16 |
| `Amm` | Constant-product pool, potential function `xy/S^2` | 15 |
| `ConcentratedLiquidity` | Tick ranges, boundary attribution, fee growth | 21 |
| `Liquidation` | Collateral/debt, health-factor improvement band | 23 |
| `ScaledBalance` | Index-scaled balances, rounding direction | 16 |
| `FlashLoan` | Fee accounting, direct-transfer repayment, reentrancy | 42 |
| `Oracle` | Staleness, phase rollover, circuit-breaker path dependence | 27 |
| `Staking` | Reward-per-token accumulator, segment dust bounds | 18 |
| `Vesting` | Linear vesting, cliff, revoke | 38 |
| `Restaking` | Slashing, queued withdrawals, reward injection | 30 |
| `Votes` | Checkpoints and delegation | 18 |
| `VoteEscrow` | Slope/bias checkpoints, capped walks | 17 |
| `Timelock` | Execution epochs, predecessor and delay changes | 25 |
| `Multisig` | Threshold signatures, configuration changes | 34 |
| `Permit` | EIP-2612 front-running, domain reuse across chain ids | 33 |
| `Uups` | Proxy upgrades, nested upgrade, UUID as declaration only | 30 |
| `Bridge` | Message replay, relayer assumptions | 18 |
| `MerkleAirdrop` | Per-index vs. per-account uniqueness across tree versions | 27 |
| `Erc721` | Approvals cleared before callbacks, enumerable swap-pop | 20 |
| `Erc1155` | Batch transfers, empty-batch approval, nested effects | 10 |
| `EntryPoint` | ERC-4337 validation/execution phases, postOp reverts | 33 |
| `SessionKey` | Session-key policy: parameter-level caps, periodic rate bound, validate/execute recheck | 31 |
| `Paymaster` | ERC-4337 paymaster caps, postOp recording leak, v0.6/v0.7 fee model variants | 22 |
| `ModularAccount` | ERC-7579 modules: executor equivalence, hook-removal conjunction, uninstall modes | 25 |
| `Eip7702` | EIP-7702 delegation: authorization revival, initialization window, wildcard replay | 29 |
| `Bundler` | ERC-4337 bundler reputation: slack after division, decay, seen/included intersection | 24 |

642 tests total. Default profile: fuzz 512 runs, invariants 128 runs x 64
depth — sized so the whole suite runs in CI in a few minutes. Raise them
locally for a deeper search:

```sh
FOUNDRY_FUZZ_RUNS=10000 FOUNDRY_INVARIANT_RUNS=1000 forge test
```

## Against production code

One suite runs against the real codebase instead of a mock, so it lives
where that code is:

- **Morpho Blue** — a stateful invariant suite for a single market, on the
  [`test/invariant-suite`](https://github.com/silentbypass1984/morpho-blue/tree/test/invariant-suite)
  branch of a fork. 8/8 passing. Upstream accepts PRs and issues from
  collaborators only, so it was not submitted; it is kept as a standalone
  reproduction fixture.

## Run

```sh
forge install foundry-rs/forge-std@v1.9.7 --no-git
forge test
```

Solidity 0.8.26, Cancun. MIT licensed.
