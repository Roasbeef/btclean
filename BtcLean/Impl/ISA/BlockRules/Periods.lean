import BtcLean.Impl.ISA.BlockRules.SoftFork

/-!
  # The states at the ends of the earlier periods

  btcd goes back from the last block of the last full period to the ends of the earlier
  periods. Then it computes the states in the other direction. The list `chain` ends at the
  first of these blocks, and `j` counts the periods behind it.

  Checked claims:
  * `periodState_end`: behind the last period the state is `defined`.
  * `periodState_early`: it is `defined` if the vote has not started.
  * `periodState_step`: otherwise it follows from the state one period earlier.
  * `deploymentState_last`: the state of a block is the state of the last full period.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Consensus

variable {F : SoftFork} {period threshold n j : Nat} {chain : List BlockHeader}

/-- The state behind the end of the period that is `j` periods before the end of the chain. -/
def periodState (F : SoftFork) (period threshold : Nat) (chain : List BlockHeader) (j : Nat) :
    ThresholdState :=
  deploymentState (F.checker period threshold) F.speedy (chain.drop (j * period))

/-- There is no earlier period. -/
theorem periodState_end (len : chain.length = n * period) :
    periodState F period threshold chain n = .defined := by
  rw [periodState, List.drop_of_length_le len.le, deploymentState, List.length_nil, Nat.zero_div,
    deploymentPeriod]

private theorem split_period (some : 0 < period) (len : chain.length = n * period) (lt : j < n) :
    (chain.drop (j * period)).length = (n - j - 1 + 1) * period := by
  rw [List.length_drop, len, ← Nat.sub_mul]
  congr 1
  omega

private theorem whole_parent {c : ThresholdChecker} {k : Nat} (len : chain.length = k * c.period) :
    c.periodParent chain k = chain := by
  rw [ThresholdChecker.periodParent, len, Nat.sub_self, List.drop_zero]

private theorem periodState_eq (some : 0 < period) (len : chain.length = n * period) (lt : j < n) :
    periodState F period threshold chain j =
      if (medianTimePast (chain.drop (j * period)) : Int) < (F.checker period threshold).beginTime
      then .defined else deploymentStep (F.checker period threshold) F.speedy
        (periodState F period threshold chain (j + 1)) (chain.drop (j * period))
        (chain.drop (j * period)).length := by
  have size := split_period some len lt
  have here : (chain.drop (j * period)).length / (F.checker period threshold).period =
      n - j - 1 + 1 := by
    rw [size]
    exact Nat.mul_div_cancel _ some
  rw [periodState, deploymentState, here, deploymentPeriod,
    whole_parent (c := F.checker period threshold) size]
  congr 1
  rw [size]
  congr 1
  have next : (chain.drop ((j + 1) * period)).length = (n - j - 1) * period := by
    rw [List.length_drop, len, ← Nat.sub_mul]
    congr 1
  rw [periodState, deploymentState, show (chain.drop ((j + 1) * period)).length /
    (F.checker period threshold).period = n - j - 1 by rw [next]; exact Nat.mul_div_cancel _ some]
  rw [Nat.succ_mul, ← List.drop_drop]
  refine (deploymentPeriod_drop _ (le_of_eq ?_)).symm
  rw [List.drop_drop, ← Nat.succ_mul]
  exact next.symm

/-- The vote has not started. -/
theorem periodState_early (some : 0 < period) (len : chain.length = n * period) (lt : j < n)
    (early : (medianTimePast (chain.drop (j * period)) : Int) <
      (F.checker period threshold).beginTime) :
    periodState F period threshold chain j = .defined := by
  rw [periodState_eq some len lt, ite_eq_left early]

/-- The state follows from the state one period earlier. -/
theorem periodState_step (some : 0 < period) (len : chain.length = n * period) (lt : j < n)
    (begun : (F.checker period threshold).beginTime ≤
      (medianTimePast (chain.drop (j * period)) : Int)) :
    periodState F period threshold chain j =
      deploymentStep (F.checker period threshold) F.speedy
        (periodState F period threshold chain (j + 1)) (chain.drop (j * period))
        (chain.drop (j * period)).length := by
  rw [periodState_eq some len lt, ite_eq_right (not_lt_of_ge begun)]

/-- The state of a block is the state of the last full period. -/
theorem deploymentState_last (some : 0 < period) :
    deploymentState (F.checker period threshold) F.speedy chain =
      periodState F period threshold (chain.drop (chain.length % period)) 0 := by
  have cut : (chain.drop (chain.length % period)).length = chain.length / period * period := by
    rw [List.length_drop]
    have := Nat.div_add_mod' chain.length period
    omega
  have here : (chain.drop (chain.length % period)).length / (F.checker period threshold).period =
      chain.length / period := by
    rw [cut]
    exact Nat.mul_div_cancel _ some
  rw [periodState, Nat.zero_mul, List.drop_zero, deploymentState, deploymentState, here]
  exact (deploymentPeriod_drop _ cut.ge).symm

end BtcLean.Impl.ISA.BlockRules
