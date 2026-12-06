import BtcLean
/-!
  # Core's `versionbits_tests` on the BIP9 state machine

  Bitcoin Core v28.0's `versionbits_test` (`src/test/versionbits_tests.cpp:186-265`)
  mines fake chains with `Mine(height, nTime, nVersion)`, which appends
  blocks with the given time and version until the chain has `height`
  blocks, and checks `GetStateFor` and `GetStateSinceHeightFor` of the block
  after the tip with four checkers: start `TestTime(10000)`, timeout
  `TestTime(20000)`, period 1000, threshold 900, and the condition
  `nVersion & 0x100` (lines 31-45); the same with a minimum activation height
  of 15,000 (lines 47-51); and the same with the start time `ALWAYS_ACTIVE`
  and `NEVER_ACTIVE` (lines 53-63). `TestTime(h)` is `1415926536 + 600 * h`
  (line 16).

  Core runs each check on a random subset of six checkers with separate
  caches, to show that a missing cache entry does not change an answer;
  every expected value is fixed, so the random choice does not affect what
  is checked. `ThresholdChecker.stateFor` has no cache, which corresponds to
  Core's checkers that skip the earlier checks. Each `#guard` below is one of
  Core's five chains, step for step: `mine` is `Mine`, `state e d` is
  `TestState(e, d)` (with `e` for both when Core passes one), and
  `since h d` is `TestStateSinceHeight(h, d)`. Every `state` step also checks
  that the always-active checker gives `active` and the never-active
  checker gives `failed`, and every `since` step that both give 0, as Core's
  `TestState` and `TestStateSinceHeight` do (lines 120-170).

  The `check_computeblockversion` half of the file (lines 267-460) tests
  block-version computation for mining, which is not consensus and is not
  transcribed.
-/

namespace Tests.VersionBits

open BtcLean BtcLean.Consensus

set_option linter.hashCommand false

/-- `TestTime(h)`: one block every 600 seconds after 1,415,926,536
(`versionbits_tests.cpp:16`). -/
def testTime (height : Nat) : UInt32 := UInt32.ofNat (1415926536 + 600 * height)

/-- The base checker of `TestConditionChecker` (`versionbits_tests.cpp:31-45`). -/
def checker : ThresholdChecker where
  condition header := header.version &&& 0x100 != 0
  beginTime := (testTime 10000).toNat
  endTime := (testTime 20000).toNat
  minActivationHeight := 0
  period := 1000
  threshold := 900

/-- `TestDelayedActivationConditionChecker`: a minimum activation height of
15,000 (`versionbits_tests.cpp:47-51`). -/
def checkerDelayed : ThresholdChecker := { checker with minActivationHeight := 15000 }

/-- `TestAlwaysActiveConditionChecker` (`versionbits_tests.cpp:53-57`). -/
def checkerAlways : ThresholdChecker :=
  { checker with beginTime := ThresholdChecker.alwaysActive }

/-- `TestNeverActiveConditionChecker` (`versionbits_tests.cpp:59-63`). -/
def checkerNever : ThresholdChecker :=
  { checker with beginTime := ThresholdChecker.neverActive }

/-- One step of a `VersionBitsTester` chain. -/
inductive Step where
  /-- `Mine(height, nTime, nVersion)`. -/
  | mine (height : Nat) (time : UInt32) (version : UInt32)
  /-- `TestState(exp, exp_delayed)`. -/
  | state (expected expectedDelayed : ThresholdState)
  /-- `TestStateSinceHeight(height, height_delayed)`. -/
  | since (height heightDelayed : Nat)

/-- `Mine`: put headers with `time` and `version` on top of the tip-first
chain until it has `height` headers (`versionbits_tests.cpp:104-115`). -/
def mineOnto (chain : List BlockHeader) (height : Nat) (time version : UInt32) : List BlockHeader :=
  List.replicate (height - chain.length) ⟨version, 0, 0, time, 0, 0⟩ ++ chain

/-- Whether one step's checks pass on `chain`. -/
def stepPasses (chain : List BlockHeader) : Step → Bool
  | .mine .. => true
  | .state expected expectedDelayed =>
    checker.stateFor chain == expected && checkerDelayed.stateFor chain == expectedDelayed
      && checkerAlways.stateFor chain == .active && checkerNever.stateFor chain == .failed
  | .since height heightDelayed =>
    checker.stateSinceHeightFor chain == height
      && checkerDelayed.stateSinceHeightFor chain == heightDelayed
      && checkerAlways.stateSinceHeightFor chain == 0
      && checkerNever.stateSinceHeightFor chain == 0

/-- Run a tester's steps from the empty chain; `true` when every check
passes. -/
def run (steps : List Step) : Bool :=
  (steps.foldl (fun (acc : List BlockHeader × Bool) step =>
    let chain := match step with
      | .mine height time version => mineOnto acc.1 height time version
      | _ => acc.1
    (chain, acc.2 && stepPasses chain step)) ([], true)).2

open ThresholdState in
/-- `state e` for `TestState(e)`. -/
def st (expected : ThresholdState) : Step := .state expected expected

/-- `since h` for `TestStateSinceHeight(h)`. -/
def sn (height : Nat) : Step := .since height height

open ThresholdState Step

-- DEFINED -> STARTED after timeout reached -> FAILED (lines 190-201).
#guard run [st defined, sn 0,
  mine 1 (testTime 1) 0x100, st defined, sn 0,
  mine 11 (testTime 11) 0x100, st defined, sn 0,
  mine 989 (testTime 989) 0x100, st defined, sn 0,
  mine 999 (testTime 20000) 0x100, st defined, sn 0,
  mine 1000 (testTime 20000) 0, st started, sn 1000,
  mine 1999 (testTime 30001) 0, st started, sn 1000,
  mine 2000 (testTime 30002) 0x100, st failed, sn 2000,
  mine 2001 (testTime 30003) 0x100, st failed, sn 2000,
  mine 2999 (testTime 30004) 0x100, st failed, sn 2000,
  mine 3000 (testTime 30005) 0x100, st failed, sn 2000,
  mine 4000 (testTime 30006) 0x100, st failed, sn 2000]

-- DEFINED -> STARTED -> FAILED (lines 203-211).
#guard run [st defined, sn 0,
  mine 1 (testTime 1) 0, st defined, sn 0,
  mine 1000 (testTime 10000 - 1) 0x100, st defined, sn 0,
  mine 2000 (testTime 10000) 0x100, st started, sn 2000,
  mine 2051 (testTime 10010) 0, st started, sn 2000,
  mine 2950 (testTime 10020) 0x100, st started, sn 2000,
  mine 3000 (testTime 20000) 0, st failed, sn 3000,
  mine 4000 (testTime 20010) 0x100, st failed, sn 3000]

-- DEFINED -> STARTED -> LOCKEDIN after timeout reached -> ACTIVE
-- (lines 213-223).
#guard run [st defined, sn 0,
  mine 1 (testTime 1) 0, st defined, sn 0,
  mine 1000 (testTime 10000 - 1) 0x101, st defined, sn 0,
  mine 2000 (testTime 10000) 0x101, st started, sn 2000,
  mine 2999 (testTime 30000) 0x100, st started, sn 2000,
  mine 3000 (testTime 30000) 0x100, st lockedIn, sn 3000,
  mine 3999 (testTime 30001) 0, st lockedIn, sn 3000,
  mine 4000 (testTime 30002) 0, state active lockedIn, since 4000 3000,
  mine 14333 (testTime 30003) 0, state active lockedIn, since 4000 3000,
  mine 24000 (testTime 40000) 0, st active, since 4000 15000]

-- DEFINED -> STARTED -> LOCKEDIN before timeout -> ACTIVE (lines 225-238).
#guard run [st defined,
  mine 1 (testTime 1) 0, st defined, sn 0,
  mine 1000 (testTime 10000 - 1) 0x101, st defined, sn 0,
  mine 2000 (testTime 10000) 0x101, st started, sn 2000,
  mine 2050 (testTime 10010) 0x200, st started, sn 2000,
  mine 2950 (testTime 10020) 0x100, st started, sn 2000,
  mine 2999 (testTime 19999) 0x200, st started, sn 2000,
  mine 3000 (testTime 29999) 0x200, st lockedIn, sn 3000,
  mine 3999 (testTime 30001) 0, st lockedIn, sn 3000,
  mine 4000 (testTime 30002) 0, state active lockedIn, since 4000 3000,
  mine 14333 (testTime 30003) 0, state active lockedIn, since 4000 3000,
  mine 15000 (testTime 40000) 0, st active, since 4000 15000,
  mine 24000 (testTime 40000) 0, st active, since 4000 15000]

-- DEFINED multiple periods -> STARTED multiple periods -> FAILED
-- (lines 240-251).
#guard run [st defined, sn 0,
  mine 999 (testTime 999) 0, st defined, sn 0,
  mine 1000 (testTime 1000) 0, st defined, sn 0,
  mine 2000 (testTime 2000) 0, st defined, sn 0,
  mine 3000 (testTime 10000) 0, st started, sn 3000,
  mine 4000 (testTime 10000) 0, st started, sn 3000,
  mine 5000 (testTime 10000) 0, st started, sn 3000,
  mine 5999 (testTime 20000) 0, st started, sn 3000,
  mine 6000 (testTime 20000) 0, st failed, sn 6000,
  mine 7000 (testTime 20000) 0x100, st failed, sn 6000,
  mine 24000 (testTime 20000) 0x100, st failed, sn 6000]

-- One signalling block fewer than the threshold: the third chain with the
-- period from 2,000 to 2,999 holding 101 non-signalling blocks, so 899
-- signal, does not lock in at 3,000; its parent is past the timeout, so it
-- fails instead.
#guard run [mine 1000 (testTime 10000 - 1) 0x101,
  mine 2101 (testTime 10000) 0, mine 2999 (testTime 30000) 0x100,
  mine 3000 (testTime 30000) 0x100, st failed]

/-! ## The network deployments -/

-- The version-bits condition: top bits `001` and the deployment's bit.
#guard VersionBitsParams.mainnet.taproot.signals ⟨0x20000004, 0, 0, 0, 0, 0⟩
#guard !VersionBitsParams.mainnet.taproot.signals ⟨0x20000000, 0, 0, 0, 0, 0⟩
#guard !VersionBitsParams.mainnet.taproot.signals ⟨0x60000004, 0, 0, 0, 0, 0⟩
#guard !VersionBitsParams.mainnet.taproot.signals ⟨0x00000004, 0, 0, 0, 0, 0⟩
#guard VersionBitsParams.regtest.testDummy.signals ⟨0x30000000, 0, 0, 0, 0, 0⟩

-- Mainnet and testnet3 Taproot are DEFINED for the genesis block; testnet4,
-- signet and regtest Taproot are ACTIVE for it.
#guard (VersionBitsParams.mainnet.taproot.checker 2016 1815).stateFor [] == .defined
#guard (VersionBitsParams.testnet3.taproot.checker 2016 1512).stateFor [] == .defined
#guard (VersionBitsParams.testnet4.taproot.checker 2016 1512).stateFor [] == .active
#guard (VersionBitsParams.signet.taproot.checker 2016 1815).stateFor [] == .active
#guard (VersionBitsParams.regtest.taproot.checker 144 108).stateFor [] == .active

-- Regtest's test dummy (start time 0) is STARTED from the second period:
-- every median time past is at least 0. With all 144 blocks of that period
-- signalling it locks in at 288 and activates at 432.
#guard (VersionBitsParams.regtest.testDummy.checker 144 108).stateFor
  (mineOnto [] 143 1296688602 0x20000000) == .defined
#guard (VersionBitsParams.regtest.testDummy.checker 144 108).stateFor
  (mineOnto [] 144 1296688602 0x20000000) == .started
#guard (VersionBitsParams.regtest.testDummy.checker 144 108).stateFor
  (mineOnto (mineOnto [] 144 1296688602 0x20000000) 288 1296688602 0x30000000) == .lockedIn
#guard (VersionBitsParams.regtest.testDummy.checker 144 108).stateFor
  (mineOnto (mineOnto [] 144 1296688602 0x20000000) 432 1296688602 0x30000000) == .active
#guard (VersionBitsParams.regtest.testDummy.checker 144 108).stateSinceHeightFor
  (mineOnto (mineOnto [] 144 1296688602 0x20000000) 500 1296688602 0x30000000) == 432

end Tests.VersionBits
