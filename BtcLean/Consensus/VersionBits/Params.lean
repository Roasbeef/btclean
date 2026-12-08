import BtcLean.Consensus.VersionBits.Deployment
/-!
  # Version-bits parameters of each network

  Bitcoin Core v28.0 keeps two BIP9 deployments, `DEPLOYMENT_TESTDUMMY` and
  `DEPLOYMENT_TAPROOT` (`src/consensus/params.h:32-37`); every other soft
  fork (BIP34, BIP65, BIP66, CSV, segwit) is buried at a height
  (`params.h:22-29`). `VersionBitsParams` holds the signalling period
  (`nMinerConfirmationWindow`), the threshold
  (`nRuleChangeActivationThreshold`) and the two deployments, and the five
  network instances hold `chainparams.cpp`'s values:

  | network  | period | threshold | taproot                            | testdummy   |
  |----------|--------|-----------|------------------------------------|-------------|
  | mainnet  | 2016   | 1815      | 1619222400 to 1628640000, min 709632 | never       |
  | testnet3 | 2016   | 1512      | 1619222400 to 1628640000, min 0    | never       |
  | testnet4 | 2016   | 1512      | always active                      | never       |
  | signet   | 2016   | 1815      | always active                      | never       |
  | regtest  | 144    | 108       | always active                      | from time 0 |

  Taproot signals on bit 2 and the test dummy on bit 28; "never" is
  `NEVER_ACTIVE`, and every timeout not listed is `NO_TIMEOUT`.

  ## What the states decide in v28.0

  Nothing in v28.0's block validation reads either deployment's state.
  `GetBlockScriptFlags` (`src/validation.cpp:2361-2400`) starts every block
  from P2SH, WITNESS and TAPROOT, replaces them for a block in
  `script_flag_exceptions`, and adds DERSIG, CHECKLOCKTIMEVERIFY,
  CHECKSEQUENCEVERIFY and NULLDUMMY through `DeploymentActiveAt` on the
  four buried deployments, for which `DeploymentActiveAt` is a height
  comparison (`src/deploymentstatus.h:27-31`). The two deployments' states
  are read only by the `getdeploymentinfo` RPC
  (`src/rpc/blockchain.cpp:1378-1379`), by block-version computation for
  mining (`ComputeBlockVersion`, `src/versionbits.cpp:225-240`), and,
  through `ComputeBlockVersion`, by the unknown-version warning
  (`validation.cpp:2338-2359`). So Taproot's script rules are enforced from
  genesis on every network, except at mainnet's Taproot exception block,
  whatever the version-bits state says, and
  `ScriptFlagParams.blockScriptFlags` already selects exactly that.
  `Bip9Deployment.ActiveAfter` is the version-bits overload of
  `DeploymentActiveAfter` (`deploymentstatus.h:20-24`), whose answer is
  `State(pindexPrev) == ACTIVE`, for a rule a later release might gate on
  it.

  On mainnet Taproot activated at 709,632, the first block of period 352,
  after locking in during the 2021 signalling window. The tree does not
  hold the signalling headers, so that outcome is not derived here. What is
  proved is the reduction: on a chain satisfying `time-too-old`, a lock-in
  in any period before 352 gives `lockedIn` through period 351 and `active`
  from period 352, the period starting at height 709,632
  (`mainnet_taproot_active_of_lockedIn`), because `min_activation_height` is
  709,632 and 709,632 is `352 * 2016`.

  Testnet3 has the same signalling window with threshold 1512 and minimum
  activation height 0 (`chainparams.cpp:237-240`), so a lock-in there is
  followed by `active` in the next period
  (`testnet3_taproot_active_of_lockedIn`). The period in which testnet3
  locked Taproot in is not stated or derived here either.

  Both outcomes, mainnet's lock-in before period 352 and testnet3's lock-in
  period, remain assumed (issue #41). No v28.0 consensus rule reads either, as above.
  The local data used for testnet3's BIP34 facts
  (`scripts/testnet3_pre_bip34_coinbases.py`) are block files from April
  2018, three years before the 2021 signalling, so they cannot settle
  either; deriving them would need the 2021 signalling headers of each
  network.

  Checked claims:
  * `VersionBitsParams.testnet4_taproot_active`,
    `VersionBitsParams.signet_taproot_active`,
    `VersionBitsParams.regtest_taproot_active`: on testnet4, signet and
    regtest Taproot is `active` after every chain.
  * `VersionBitsParams.testDummy_failed`: on mainnet, testnet3, testnet4 and
    signet the test dummy is `failed` after every chain.
  * `VersionBitsParams.mainnet_taproot_active_of_lockedIn`: on mainnet, on a
    chain satisfying `time-too-old`, Taproot `lockedIn` in a period `k₀`
    before period 352 stays `lockedIn` up to period 351 and is `active` in
    period 352, whose first height is 709,632.
  * `VersionBitsParams.testnet3_taproot_active_of_lockedIn`: on testnet3,
    on a chain satisfying `time-too-old`, Taproot `lockedIn` in a period is
    `active` in the next.
-/

namespace BtcLean.Consensus

open ThresholdChecker

/-- The version-bits parameters of a network: the signalling period and
threshold, and the two BIP9 deployments of v28.0
(`consensus/params.h:32-37, 105-107`). -/
structure VersionBitsParams where
  /-- The number of blocks in a signalling period
  (`nMinerConfirmationWindow`). -/
  period : Nat
  /-- The number of signalling blocks in a period that locks a deployment in
  (`nRuleChangeActivationThreshold`). -/
  threshold : Nat
  /-- The test deployment (`DEPLOYMENT_TESTDUMMY`). -/
  testDummy : Bip9Deployment
  /-- The Taproot deployment (`DEPLOYMENT_TAPROOT`). -/
  taproot : Bip9Deployment

/-- Whether deployment `d` is active for the block after the head of the
tip-first chain `chain`, under the period and threshold of `vb`: the
version-bits overload of `DeploymentActiveAfter`
(`deploymentstatus.h:20-24`). `DeploymentActiveAt` of a block is this for
its parent's chain (`deploymentstatus.h:33-37`). -/
def Bip9Deployment.ActiveAfter (vb : VersionBitsParams) (d : Bip9Deployment)
    (chain : List BlockHeader) : Prop :=
  (d.checker vb.period vb.threshold).stateFor chain = .active

namespace VersionBitsParams

/-- The test deployment as every network but regtest sets it: bit 28, never
active, no timeout (`chainparams.cpp:107-110, 231-234, 330-333, 470-473`). -/
def neverActiveTestDummy : Bip9Deployment where
  bit := 28
  startTime := neverActive
  timeout := noTimeout
  minActivationHeight := 0

/-- Taproot as testnet4, signet and regtest set it: bit 2, always active, no
timeout (`chainparams.cpp:336-339, 476-479, 553-556`). -/
def alwaysActiveTaproot : Bip9Deployment where
  bit := 2
  startTime := alwaysActive
  timeout := noTimeout
  minActivationHeight := 0

/-- Bitcoin Core v28.0's mainnet version-bits values
(`chainparams.cpp:105-116`). -/
def mainnet : VersionBitsParams where
  period := 2016
  threshold := 1815
  testDummy := neverActiveTestDummy
  taproot :=
    { bit := 2
      startTime := 1619222400
      timeout := 1628640000
      minActivationHeight := 709632 }

/-- Bitcoin Core v28.0's testnet3 version-bits values
(`chainparams.cpp:229-240`). -/
def testnet3 : VersionBitsParams where
  period := 2016
  threshold := 1512
  testDummy := neverActiveTestDummy
  taproot :=
    { bit := 2
      startTime := 1619222400
      timeout := 1628640000
      minActivationHeight := 0 }

/-- Bitcoin Core v28.0's testnet4 version-bits values
(`chainparams.cpp:328-339`). -/
def testnet4 : VersionBitsParams where
  period := 2016
  threshold := 1512
  testDummy := neverActiveTestDummy
  taproot := alwaysActiveTaproot

/-- Bitcoin Core v28.0's default signet version-bits values
(`chainparams.cpp:466-479`). -/
def signet : VersionBitsParams where
  period := 2016
  threshold := 1815
  testDummy := neverActiveTestDummy
  taproot := alwaysActiveTaproot

/-- Bitcoin Core v28.0's regtest version-bits values, without `-vbparams`
(`chainparams.cpp:545-556`). -/
def regtest : VersionBitsParams where
  period := 144
  threshold := 108
  testDummy :=
    { bit := 28
      startTime := 0
      timeout := noTimeout
      minActivationHeight := 0 }
  taproot := alwaysActiveTaproot

/-- On testnet4 Taproot is active after every chain. -/
theorem testnet4_taproot_active (chain : List BlockHeader) :
    testnet4.taproot.ActiveAfter testnet4 chain :=
  stateFor_of_alwaysActive rfl chain

/-- On signet Taproot is active after every chain. -/
theorem signet_taproot_active (chain : List BlockHeader) :
    signet.taproot.ActiveAfter signet chain :=
  stateFor_of_alwaysActive rfl chain

/-- On regtest Taproot is active after every chain. -/
theorem regtest_taproot_active (chain : List BlockHeader) :
    regtest.taproot.ActiveAfter regtest chain :=
  stateFor_of_alwaysActive rfl chain

/-- On mainnet, testnet3, testnet4 and signet the test dummy is `failed` after
every chain. -/
theorem testDummy_failed (chain : List BlockHeader) :
    (mainnet.testDummy.checker mainnet.period mainnet.threshold).stateFor chain = .failed ∧
      (testnet3.testDummy.checker testnet3.period testnet3.threshold).stateFor chain = .failed ∧
      (testnet4.testDummy.checker testnet4.period testnet4.threshold).stateFor chain = .failed ∧
      (signet.testDummy.checker signet.period signet.threshold).stateFor chain = .failed :=
  ⟨stateFor_of_neverActive rfl chain, stateFor_of_neverActive rfl chain,
    stateFor_of_neverActive rfl chain, stateFor_of_neverActive rfl chain⟩

/-- On mainnet, on a chain satisfying `time-too-old`, if Taproot is
`lockedIn` in a period `k₀` before period 352, then it is `lockedIn` in every
period from `k₀` to 351 and `active` in period 352, whose first block is at
height `352 * 2016 = 709632`, the minimum activation height. -/
theorem mainnet_taproot_active_of_lockedIn {chain : List BlockHeader}
    (ht : TimestampsAfterMedian chain) {k₀ : Nat} (hk₀ : k₀ < 352)
    (hlocked : (mainnet.taproot.checker mainnet.period mainnet.threshold).stateForPeriod chain k₀ =
      .lockedIn) :
    (∀ k, k₀ ≤ k → k < 352 →
        (mainnet.taproot.checker mainnet.period mainnet.threshold).stateForPeriod chain k =
          .lockedIn) ∧
      (mainnet.taproot.checker mainnet.period mainnet.threshold).stateForPeriod chain 352 =
        .active ∧ 352 * mainnet.period = 709632 := by
  set c := mainnet.taproot.checker mainnet.period mainnet.threshold
  have hmin : c.minActivationHeight = 709632 := rfl
  have hper : c.period = 2016 := rfl
  have hlow : ∀ k, k₀ ≤ k → k < 352 → c.stateForPeriod chain k = .lockedIn := by
    intro k hk hlt
    induction k, hk using Nat.le_induction with
    | base => exact hlocked
    | succ k hle ih =>
      rw [c.stateForPeriod_succ_of_lockedIn ht (ih (by omega)), hmin, hper]
      simp only [show ¬ 709632 ≤ (k + 1) * 2016 by omega, ite_false]
  refine ⟨hlow, ?_, rfl⟩
  rw [c.stateForPeriod_succ_of_lockedIn ht (k := 351) (hlow 351 (by omega) (by omega)), hmin, hper]
  decide

/-- On testnet3, on a chain satisfying `time-too-old`, if Taproot is
`lockedIn` in a period `k`, then it is `active` in period `k + 1`: the
minimum activation height is 0. -/
theorem testnet3_taproot_active_of_lockedIn {chain : List BlockHeader}
    (ht : TimestampsAfterMedian chain) {k : Nat}
    (hlocked :
      (testnet3.taproot.checker testnet3.period testnet3.threshold).stateForPeriod chain k =
        .lockedIn) :
    (testnet3.taproot.checker testnet3.period testnet3.threshold).stateForPeriod chain (k + 1) =
      .active := by
  rw [ThresholdChecker.stateForPeriod_succ_of_lockedIn _ ht hlocked]
  rfl

end VersionBitsParams

end BtcLean.Consensus
