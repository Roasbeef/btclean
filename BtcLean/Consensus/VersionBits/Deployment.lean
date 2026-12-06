import BtcLean.Consensus.VersionBits.ThresholdChecker
/-!
  # BIP9 deployments

  `Bip9Deployment` is Bitcoin Core v28.0's `Consensus::BIP9Deployment`
  (`src/consensus/params.h:43-69`): the version bit a deployment signals on,
  its start time and timeout (median times past, or the special start times
  `ALWAYS_ACTIVE` and `NEVER_ACTIVE`), and its minimum activation height.

  A block signals for a deployment when its version has the top three bits
  `001` (`(nVersion & VERSIONBITS_TOP_MASK) == VERSIONBITS_TOP_BITS`) and
  the deployment's bit set (`VersionBitsConditionChecker::Condition`,
  `src/versionbits.cpp:191-194`; `src/versionbits.h:16-18`). The header's
  `UInt32` version holds the same 32 bits as Core's `int32_t`, so the masks
  apply to it unchanged. `Bip9Deployment.checker` builds the
  `ThresholdChecker` Core's `VersionBitsConditionChecker` is, given the
  network's period (`nMinerConfirmationWindow`) and threshold
  (`nRuleChangeActivationThreshold`) (`versionbits.cpp:185-189`).

  Checked claims:
  * `Bip9Deployment.signals_iff`: a header signals exactly when the top
    three bits of its version are `001` and the deployment's bit is set.
-/

namespace BtcLean.Consensus

/-- A BIP9 deployment's parameters (`Consensus::BIP9Deployment`,
`consensus/params.h:43-69`). -/
structure Bip9Deployment where
  /-- The version bit the deployment signals on (`bit`). -/
  bit : Nat
  /-- The median time past at which signalling starts, or `-1`
  (`ALWAYS_ACTIVE`) or `-2` (`NEVER_ACTIVE`) (`nStartTime`). -/
  startTime : Int
  /-- The median time past at which a deployment not yet locked in fails
  (`nTimeout`). -/
  timeout : Int
  /-- The lowest height a locked-in deployment may activate at
  (`min_activation_height`). -/
  minActivationHeight : Nat
  deriving DecidableEq

namespace Bip9Deployment

/-- The mask of the version's top three bits (`VERSIONBITS_TOP_MASK`,
`versionbits.h:18`). -/
def topMask : UInt32 := 0xe0000000

/-- The value of the top three bits of a signalling version
(`VERSIONBITS_TOP_BITS`, `versionbits.h:16`). -/
def topBits : UInt32 := 0x20000000

/-- The deployment's bit as a mask (`Mask`, `versionbits.cpp:198`). -/
def mask (d : Bip9Deployment) : UInt32 := 1 <<< d.bit.toUInt32

/-- Whether a header signals for the deployment
(`VersionBitsConditionChecker::Condition`, `versionbits.cpp:191-194`). -/
def signals (d : Bip9Deployment) (header : BlockHeader) : Bool :=
  (header.version &&& topMask) == topBits && (header.version &&& d.mask) != 0

/-- A header signals exactly when the top three bits of its version are `001`
and the deployment's bit is set. -/
theorem signals_iff (d : Bip9Deployment) (header : BlockHeader) :
    d.signals header = true ↔
      header.version &&& topMask = topBits ∧ header.version &&& d.mask ≠ 0 := by
  simp [signals]

/-- The threshold checker of a deployment on a network with signalling
period `period` and threshold `threshold` (`VersionBitsConditionChecker`,
`versionbits.cpp:180-199`). -/
def checker (d : Bip9Deployment) (period threshold : Nat) : ThresholdChecker where
  condition := d.signals
  beginTime := d.startTime
  endTime := d.timeout
  minActivationHeight := d.minActivationHeight
  period := period
  threshold := threshold

end Bip9Deployment

end BtcLean.Consensus
