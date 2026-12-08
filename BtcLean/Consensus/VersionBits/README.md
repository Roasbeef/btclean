# BtcLean/Consensus/VersionBits

BIP9 version-bits deployment state as Bitcoin Core v28.0 computes it
([`versionbits.cpp`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/versionbits.cpp)),
as a pure function over a tip-first header chain, and the two deployments
v28.0 still carries on each network.

## The state machine

`ThresholdState` is Core's five states. `ThresholdChecker` holds what
`AbstractThresholdConditionChecker` reads: the signalling condition, start
time, timeout, minimum activation height, period and threshold.
`ThresholdChecker.stateFor` is `GetStateFor`: `ALWAYS_ACTIVE` and
`NEVER_ACTIVE` first, then the state of the period the next block falls in,
computed by `stateForPeriod` as Core's walk back and forward computes it
from an empty cache. `stateSinceHeightFor` is `GetStateSinceHeightFor`.
Core's cache records `DEFINED` at a block whose median time past is before
the start, whatever came before it; on a chain satisfying `time-too-old` the
median time past never decreases, so the cache order changes no answer, and
the terminal-state theorems take that chain property as their hypothesis.

Checked claims:

- `ThresholdChecker.stateFor_of_alwaysActive`,
  `ThresholdChecker.stateFor_of_neverActive`: `ALWAYS_ACTIVE` gives `active`
  and `NEVER_ACTIVE` gives `failed` at every block.
- `ThresholdChecker.stateFor_nil`: the genesis block is `defined` otherwise.
- `ThresholdChecker.stateForPeriod_drop`,
  `ThresholdChecker.stateFor_drop_of_le_mod`: a period's state depends only
  on the chain up to that period's parent, so every block of a period has
  the same state and the state changes only at a period boundary.
- `ThresholdChecker.step_active`, `ThresholdChecker.step_failed`,
  `ThresholdChecker.stateForPeriod_active_of_le`,
  `ThresholdChecker.stateForPeriod_failed_of_le`: `active` and `failed` are
  kept by the transition and, on a chain satisfying `time-too-old`, by
  every later period.
- `ThresholdChecker.stateForPeriod_succ_of_lockedIn`: on such a chain the
  period after `lockedIn` is `active` exactly when its first height has
  reached the minimum activation height.

`Tests/VersionBits.lean` runs the five deterministic chains of Core's
`versionbits_test` (`src/test/versionbits_tests.cpp:189-257`) step for step
with the plain, delayed, always-active and never-active checkers, every
`TestState` and `TestStateSinceHeight` check included.

Why it matters: a soft fork deployed by signalling can be gated on a stated
function of the header chain, with the facts a proof about activation needs
(states change at boundaries, activation is final) already proved.

## The deployments of each network

`Bip9Deployment` is Core's `BIP9Deployment`, with the version-bits signal
condition (top bits `001` and the deployment's bit), and `VersionBitsParams`
holds each network's period, threshold, test dummy and Taproot deployment
(`kernel/chainparams.cpp`). Every other soft fork is buried at a height in
v28.0. No v28.0 consensus rule reads either deployment's state:
`GetBlockScriptFlags` turns TAPROOT on for every block but mainnet's
Taproot exception block and takes DERSIG, CHECKLOCKTIMEVERIFY,
CHECKSEQUENCEVERIFY and NULLDUMMY from buried heights, and the states are
read only by the `getdeploymentinfo` RPC, block-version computation for
mining, and the unknown-version warning. So
`ScriptFlagParams.blockScriptFlags` is already the flag selection of every
network, and `Bip9Deployment.ActiveAfter` is there for a rule a later
release gates on signalling.

Checked claims:

- `VersionBitsParams.testnet4_taproot_active`,
  `VersionBitsParams.signet_taproot_active`,
  `VersionBitsParams.regtest_taproot_active`: Taproot is always active on
  testnet4, signet and regtest.
- `VersionBitsParams.testDummy_failed`: the test dummy is never active on
  mainnet, testnet3, testnet4 and signet.
- `VersionBitsParams.mainnet_taproot_active_of_lockedIn`: on mainnet, on a
  chain satisfying `time-too-old`, a Taproot lock-in in any period before
  352 means `lockedIn` up to period 351 and `active` from period 352, whose
  first block is at height 709,632.
- `VersionBitsParams.testnet3_taproot_active_of_lockedIn`: on testnet3, on
  a chain satisfying `time-too-old`, a Taproot lock-in in a period means
  `active` in the next, since the minimum activation height is 0.

The tree does not hold mainnet's 2021 signalling headers, so the lock-in
itself is not derived; the theorem reduces Taproot's activation height to
it. The same holds for testnet3: its lock-in period is neither stated nor
derived. Both remain assumed, no v28.0 consensus rule reads either, and the
local testnet3 block files the tree's BIP34 check used end in April 2018,
before the 2021 signalling, so they cannot settle them.

Why it matters: it states precisely why the flag function needs no
version-bits input in v28.0, and what of Taproot's activation follows from
the parameters alone.
