import BtcLean.Consensus.VersionBits.Deployment

/-!
  # The states of a deployment in btcd

  btcd counts the version bits of the blocks to find out if the rules of a
  deployment are active. The function `thresholdStateTransition` is close to that
  of Bitcoin Core v28.0. They differ for a deployment that is not "speedy", which
  means that it has no threshold of its own and no lowest height for its start.
  For such a deployment btcd looks at the timeout before it counts, as BIP 9 says.

  Checked claims:
  * `deploymentPeriod_speedy`: for a speedy deployment btcd has the states of Core.
  * `deploymentPeriod_drop`: the state of a period depends only on the blocks
    before it.
  * `deploymentPeriod_active_of_le`: an active deployment stays active if the
    times of the blocks satisfy `time-too-old`.
  * `deploymentState_active_iff`: if a deployment is locked in during the period
    `k`, then it is active exactly from the next period on.
  * `deploymentState_buried`: this holds for every chain that agrees with one chain
    that locks the deployment in.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Consensus

variable {c : ThresholdChecker} {speedy : Bool} {chain : List BlockHeader} {k k' : Nat}

/-- The transition at the last block of a period in btcd. The list `parent` ends at
this block, and `next` is the height of the block behind it. -/
def deploymentStep (c : ThresholdChecker) (speedy : Bool) (state : ThresholdState)
    (parent : List BlockHeader) (next : Nat) : ThresholdState :=
  match state with
  | .defined =>
    if speedy = false ∧ c.endTime ≤ (medianTimePast parent : Int) then .failed
    else if c.beginTime ≤ (medianTimePast parent : Int) then .started
    else .defined
  | .started =>
    if speedy = false ∧ c.endTime ≤ (medianTimePast parent : Int) then .failed
    else if c.threshold ≤ c.signalCount parent then .lockedIn
    else if speedy = true ∧ c.endTime ≤ (medianTimePast parent : Int) then .failed
    else .started
  | .lockedIn => if c.minActivationHeight ≤ next then .active else .lockedIn
  | .active => .active
  | .failed => .failed

/-- The state of the blocks of the period `k` in btcd. -/
def deploymentPeriod (c : ThresholdChecker) (speedy : Bool) (chain : List BlockHeader) :
    Nat → ThresholdState
  | 0 => .defined
  | k + 1 =>
    if (medianTimePast (c.periodParent chain (k + 1)) : Int) < c.beginTime then .defined
    else deploymentStep c speedy (deploymentPeriod c speedy chain k) (c.periodParent chain (k + 1))
      ((k + 1) * c.period)

/-- The state of the block behind the chain in btcd. -/
def deploymentState (c : ThresholdChecker) (speedy : Bool) (chain : List BlockHeader) :
    ThresholdState :=
  deploymentPeriod c speedy chain (chain.length / c.period)

/-- For a speedy deployment both programs have the same states. -/
theorem deploymentPeriod_speedy (c : ThresholdChecker) (chain : List BlockHeader) :
    ∀ k, deploymentPeriod c true chain k = c.stateForPeriod chain k
  | 0 => rfl
  | k + 1 => by
    rw [deploymentPeriod, ThresholdChecker.stateForPeriod, deploymentPeriod_speedy c chain k]
    split
    · rfl
    · cases c.stateForPeriod chain k <;> simp [deploymentStep, ThresholdChecker.step]

/-- The state of a period depends only on the blocks before it. -/
theorem deploymentPeriod_drop {n : Nat} :
    ∀ k, k * c.period ≤ (chain.drop n).length →
      deploymentPeriod c speedy (chain.drop n) k = deploymentPeriod c speedy chain k
  | 0, _ => rfl
  | k + 1, le => by
    have le' : k * c.period ≤ (chain.drop n).length :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) le
    simp only [deploymentPeriod, c.periodParent_drop chain le, deploymentPeriod_drop k le']

/-- A period with a state other than `defined` comes after the start time. -/
theorem start_le_of_deploymentPeriod (h : deploymentPeriod c speedy chain k ≠ .defined) :
    0 < k ∧ c.beginTime ≤ (medianTimePast (c.periodParent chain k) : Int) := by
  cases k with
  | zero => exact absurd rfl h
  | succ k =>
    refine ⟨Nat.succ_pos k, ?_⟩
    by_contra early
    exact h (by rw [deploymentPeriod, ite_eq_left (lt_of_not_ge early)])

/-- The state of the next period, if the deployment has started. -/
theorem deploymentPeriod_succ (times : TimestampsAfterMedian chain)
    (h : deploymentPeriod c speedy chain k ≠ .defined) :
    deploymentPeriod c speedy chain (k + 1) =
      deploymentStep c speedy (deploymentPeriod c speedy chain k) (c.periodParent chain (k + 1))
        ((k + 1) * c.period) := by
  have start := (start_le_of_deploymentPeriod h).2
  have later := c.medianTimePast_periodParent_le times (k := k) (k' := k + 1) (by omega)
  rw [deploymentPeriod, ite_eq_right (by omega)]

/-- An active deployment stays active. -/
theorem deploymentPeriod_active_of_le (times : TimestampsAfterMedian chain)
    (h : deploymentPeriod c speedy chain k = .active) (le : k ≤ k') :
    deploymentPeriod c speedy chain k' = .active := by
  induction k', le using Nat.le_induction with
  | base => exact h
  | succ k' _ ih => rw [deploymentPeriod_succ times (by rw [ih]; decide), ih, deploymentStep]

/-- A deployment that is locked in during the period `k` is active exactly from the
next period on. -/
theorem deploymentState_active_iff (times : TimestampsAfterMedian chain) (some : 0 < c.period)
    (locked : deploymentPeriod c speedy chain k = .lockedIn)
    (soon : c.minActivationHeight ≤ (k + 1) * c.period) :
    deploymentState c speedy chain = .active ↔ (k + 1) * c.period ≤ chain.length := by
  have active : deploymentPeriod c speedy chain (k + 1) = .active := by
    rw [deploymentPeriod_succ times (by rw [locked]; decide), locked, deploymentStep,
      ite_eq_left soon]
  rw [deploymentState, ← Nat.le_div_iff_mul_le some]
  constructor
  · intro now
    by_contra early
    have := deploymentPeriod_active_of_le times now (k' := k) (by omega)
    rw [locked] at this
    cases this
  · exact deploymentPeriod_active_of_le times active

/-- The chain `history` locks the deployment in during the period `k`. For each chain
that agrees with `history`, the deployment is active exactly from the next period on. -/
theorem deploymentState_buried {history : List BlockHeader} (some : 0 < c.period)
    (long : k * c.period ≤ history.length)
    (locked : deploymentPeriod c speedy history k = .lockedIn)
    (soon : c.minActivationHeight ≤ (k + 1) * c.period) (times : TimestampsAfterMedian chain)
    (times' : TimestampsAfterMedian history) (same : history <:+ chain ∨ chain <:+ history) :
    deploymentState c speedy chain = .active ↔ (k + 1) * c.period ≤ chain.length := by
  rcases same with ⟨more, eq⟩ | ⟨more, eq⟩
  · have cut : chain.drop more.length = history := by rw [← eq, List.drop_left]
    refine deploymentState_active_iff times some ?_ soon
    rw [← deploymentPeriod_drop (n := more.length) k (by rwa [cut]), cut, locked]
  · have cut : history.drop more.length = chain := by rw [← eq, List.drop_left]
    by_cases reach : k * c.period ≤ chain.length
    · refine deploymentState_active_iff times some ?_ soon
      rw [← cut, deploymentPeriod_drop k (by rwa [cut]), locked]
    · have few : chain.length / c.period < k := (Nat.div_lt_iff_lt_mul some).mpr (by omega)
      have next : k * c.period ≤ (k + 1) * c.period := Nat.mul_le_mul_right _ (Nat.le_succ k)
      refine iff_of_false (fun now => ?_) (by omega)
      rw [deploymentState, ← cut, deploymentPeriod_drop _ (by
        rw [cut]; exact Nat.div_mul_le_self _ _), cut] at now
      rw [deploymentPeriod_active_of_le times' now few.le] at locked
      cases locked

end BtcLean.Impl.ISA.BlockRules
