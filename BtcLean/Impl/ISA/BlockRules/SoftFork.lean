import BtcLean.Impl.ISA.BlockRules.Thresholds

/-!
  # A soft fork in the parameters of btcd

  btcd describes a soft fork with a bit of the version, the times of the vote, a
  lowest height for the new rules, a number of votes and a height from which on the
  new rules always hold. The last three numbers are zero if a network does not use
  them. A missing start time means that the vote is always open, and a missing end
  means that it never closes.

  Checked claims:
  * `SoftFork.state_nil`: the rules do not hold for the genesis block.
  * `SoftFork.begin_le`, `SoftFork.end_le`: the two times of the vote.
  * `SoftFork.state_below`: in the first period the state is `defined` or forced.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Consensus

/-- The parameters of a soft fork in btcd. -/
structure SoftFork where
  /-- The bit of the version that counts as a vote. -/
  bit : Nat
  /-- The lowest height of a block with the new rules. Zero means that there is none. -/
  lowest : Nat
  /-- The number of votes that the fork needs in a period. Zero stands for the number of
  the network. -/
  votes : Nat
  /-- From this height on the rules hold without a vote. Zero means that there is none. -/
  always : Nat
  /-- The start of the vote in seconds since 1970. -/
  start : Option Nat
  /-- The end of the vote in seconds since 1970. -/
  stop : Option Nat

namespace SoftFork

variable {F : SoftFork} {period threshold : Nat} {chain : List BlockHeader}

/-- A fork with its own number of votes or a lowest height is "speedy". It can only fail
at the end of a period without enough votes. -/
def speedy (F : SoftFork) : Bool := decide (F.lowest ≠ 0 ∨ F.votes ≠ 0)

/-- The numbers that decide about the fork on a network. -/
def checker (F : SoftFork) (period threshold : Nat) : ThresholdChecker :=
  ({ bit := F.bit
     startTime := F.start.elim 0 (↑)
     timeout := F.stop.elim ThresholdChecker.noTimeout (↑)
     minActivationHeight := F.lowest } : Bip9Deployment).checker period
    (if F.votes = 0 then threshold else F.votes)

/-- The rules hold for the block behind the chain without a vote. -/
def Forced (F : SoftFork) (chain : List BlockHeader) : Prop :=
  chain ≠ [] ∧ F.always ≠ 0 ∧ F.always ≤ chain.length

instance instDecidableForced (F : SoftFork) (chain : List BlockHeader) :
    Decidable (F.Forced chain) := inferInstanceAs (Decidable (_ ∧ _))

/-- The state of the fork for the block behind the chain. -/
def state (F : SoftFork) (period threshold : Nat) (chain : List BlockHeader) : ThresholdState :=
  if F.Forced chain then .active
  else deploymentState (F.checker period threshold) F.speedy chain

/-- The genesis block does not have the new rules. -/
theorem state_nil : F.state period threshold [] = .defined := by
  rw [state, ite_eq_right fun forced => forced.1 rfl, deploymentState, List.length_nil,
    Nat.zero_div, deploymentPeriod]

/-- Without a forced start the first period has the state `defined`. -/
theorem state_below (free : ¬F.Forced chain) (few : chain.length < period) :
    F.state period threshold chain = .defined := by
  have none : chain.length / (F.checker period threshold).period = 0 := Nat.div_eq_of_lt few
  rw [state, ite_eq_right free, deploymentState, none, deploymentPeriod]

/-- The vote has started if there is no start time or if the time has come. -/
theorem begin_le {t : Nat} : (F.checker period threshold).beginTime ≤ (t : Int) ↔
    ∀ s ∈ F.start, s ≤ t := by
  change F.start.elim 0 (↑) ≤ (t : Int) ↔ _
  cases F.start <;> simp

/-- The vote is over if there is an end and its time has come. -/
theorem end_le {t : Nat} (small : t < 2 ^ 32) :
    (F.checker period threshold).endTime ≤ (t : Int) ↔ ∃ s ∈ F.stop, s ≤ t := by
  change F.stop.elim ThresholdChecker.noTimeout (↑) ≤ (t : Int) ↔ _
  cases F.stop with
  | none =>
    simp only [Option.elim_none, Option.mem_def, reduceCtorEq, false_and, exists_false, iff_false]
    rw [ThresholdChecker.noTimeout]
    omega
  | some s => simp

end SoftFork

/-- The number of a state in btcd. -/
def stateCode : ThresholdState → Nat
  | .defined => 0
  | .started => 1
  | .lockedIn => 2
  | .active => 3
  | .failed => 4

/-- The numbers of the states are small. -/
theorem stateCode_lt (s : ThresholdState) : stateCode s < 5 := by cases s <;> decide

/-- Only the state `active` has the number 3. -/
theorem stateCode_active {s : ThresholdState} : stateCode s = 3 ↔ s = .active := by
  cases s <;> decide

end BtcLean.Impl.ISA.BlockRules
