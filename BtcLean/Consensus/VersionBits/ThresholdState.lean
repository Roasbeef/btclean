/-!
  # BIP9 threshold states

  The five states of a BIP9 deployment, Bitcoin Core v28.0's
  `ThresholdState` (`src/versionbits.h:27-33`). Every block of a retarget
  period has the same state. The genesis block is `defined`; `active` and
  `failed` are terminal. The state machine itself is in
  `VersionBits/ThresholdChecker.lean`.
-/

namespace BtcLean.Consensus

/-- The state of a BIP9 deployment for a block (`ThresholdState`,
`versionbits.h:27-33`). -/
inductive ThresholdState where
  /-- The first state; the genesis block is in it (`DEFINED`). -/
  | defined
  /-- The period's parent has a median time past at or after the start time
  (`STARTED`). -/
  | started
  /-- A period with at least the threshold of signalling blocks has passed,
  and activation waits for the minimum activation height (`LOCKED_IN`). -/
  | lockedIn
  /-- The deployment's rules are enforced; terminal (`ACTIVE`). -/
  | active
  /-- The timeout passed before lock-in; terminal (`FAILED`). -/
  | failed
  deriving DecidableEq, Repr

end BtcLean.Consensus
