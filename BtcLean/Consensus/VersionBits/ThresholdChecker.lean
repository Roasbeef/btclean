import BtcLean.Consensus.Header.Timestamp
import BtcLean.Consensus.VersionBits.ThresholdState
/-!
  # The BIP9 state machine

  Bitcoin Core v28.0 computes the state of a BIP9 deployment for the block
  after `pindexPrev` in `AbstractThresholdConditionChecker::GetStateFor`
  (`src/versionbits.cpp:9-100`). `ThresholdChecker` holds what that class
  reads through its virtual methods (`src/versionbits.h:57-76`): the
  signalling condition on a block, the start and timeout times, the minimum
  activation height, the period and the threshold.

  ## The function

  The chain is a tip-first header list ending in the genesis header; its head
  is `pindexPrev`, at height `chain.length - 1`, and the empty list is
  Core's `nullptr`. Write `P` for the period. Every block of a period has
  the state of the first block of that period, so Core moves `pindexPrev`
  back to the last block of the previous period, at height
  `kP - 1` with `k = (pindexPrev->nHeight + 1) / P = chain.length / P`
  (`versionbits.cpp:27-30`), and `stateFor` computes
  `stateForPeriod chain k`, the state of the blocks at heights `kP` to
  `kP + P - 1`.

  Core then walks back one period at a time until it reaches `nullptr` or
  a block whose median time past is before the start time, and either of
  those has state `DEFINED` (lines 32-47); it then walks forward applying
  the transition at each period's last block (lines 53-97). Without its
  cache, which only stores values the walk would recompute, that is the
  recursion `stateForPeriod`: period 0 (`nullptr`) is `defined`; period
  `k + 1` is `defined` if the median time past of its parent, the block at
  height `(k + 1)P - 1`, is before the start time, and otherwise the
  transition `step` from period `k`'s state at that parent. `step` is the
  `switch` of lines 59-95: `defined` moves to `started` at the start time;
  `started` moves to `lockedIn` when at least `threshold` of the period's
  `P` blocks signal, else to `failed` at the timeout; `lockedIn` moves to
  `active` once the next block's height, `(k + 1)P`, reaches the minimum
  activation height; `active` and `failed` stay. A start time of
  `ALWAYS_ACTIVE` (-1) gives `active` and `NEVER_ACTIVE` (-2) gives `failed`
  before any of this (lines 17-25).

  The cache matters in one way. Core's walk back stops at a block whose
  median time past is before the start time and records `DEFINED` there,
  whatever an earlier period's state was. On a chain whose median time past
  never decreases, which every chain satisfying `time-too-old` is
  (`medianTimePast_le_of_timestampsAfterMedian`), no state but `defined`
  can precede such a block, so the order in which Core fills its cache does
  not change any answer; `stateForPeriod` is what Core computes from an
  empty cache. The terminal-state theorems below take that monotonicity as
  the hypothesis `TimestampsAfterMedian chain`.

  Times are Core's `int64_t`, so the start and timeout are integers and the
  median time past is compared as an integer. The period, threshold and
  minimum activation height are natural numbers; Core's are non-negative on
  every network. A period of 0 makes Core divide by zero; here it puts every
  block in period 0, and the theorems that need a positive period say so.

  `stateSinceHeightFor` is `GetStateSinceHeightFor`
  (`versionbits.cpp:140-173`): the height of the first block of the earliest
  period, back from the current one, from which the state has not changed,
  or 0 for `defined`, `ALWAYS_ACTIVE` and `NEVER_ACTIVE`.

  Checked claims:
  * `ThresholdChecker.stateFor_of_alwaysActive`,
    `ThresholdChecker.stateFor_of_neverActive`: a start time of
    `ALWAYS_ACTIVE` gives `active`, and `NEVER_ACTIVE` gives `failed`, for
    every chain.
  * `ThresholdChecker.stateFor_nil`: the genesis block (no parent) is
    `defined` unless the start time is one of the two special values.
  * `ThresholdChecker.stateForPeriod_drop`: the state of period `k` depends
    only on the chain up to the parent of that period; an earlier tip of the
    same chain that still contains that parent gives the same state.
  * `ThresholdChecker.stateFor_drop_of_le_mod`: every block of a period has
    the same state; the state can only change at a period boundary.
  * `ThresholdChecker.step_active`, `ThresholdChecker.step_failed`: the
    transition keeps `active` and `failed`.
  * `ThresholdChecker.start_le_of_stateForPeriod_ne_defined`: a period whose
    state is not `defined` has a parent whose median time past is at or after
    the start time.
  * `ThresholdChecker.stateForPeriod_active_of_le`,
    `ThresholdChecker.stateForPeriod_failed_of_le`: on a chain whose
    timestamps satisfy `time-too-old`, once a period is `active` (or
    `failed`) every later period the chain reaches is too.
  * `ThresholdChecker.stateForPeriod_succ_of_lockedIn`: on such a chain, the
    period after a `lockedIn` period is `active` exactly when its first
    height has reached the minimum activation height.
-/

namespace BtcLean.Consensus

/-- The parameters of Core's `AbstractThresholdConditionChecker`: the
signalling condition on a block and the numbers its virtual methods return
(`versionbits.h:57-65`). -/
structure ThresholdChecker where
  /-- Whether a block signals for the deployment (`Condition`). -/
  condition : BlockHeader → Bool
  /-- The median time past at which signalling starts, or one of the
  special values `-1` (`ALWAYS_ACTIVE`) and `-2` (`NEVER_ACTIVE`)
  (`BeginTime`). -/
  beginTime : Int
  /-- The median time past at which a deployment not yet locked in fails
  (`EndTime`). -/
  endTime : Int
  /-- The lowest height a locked-in deployment may activate at
  (`MinActivationHeight`). -/
  minActivationHeight : Nat
  /-- The number of blocks in a signalling period (`Period`). -/
  period : Nat
  /-- The number of signalling blocks in a period that locks the deployment
  in (`Threshold`). -/
  threshold : Nat

namespace ThresholdChecker

/-- The start time that makes a deployment active at every block
(`BIP9Deployment::ALWAYS_ACTIVE`, `consensus/params.h:63`). -/
def alwaysActive : Int := -1

/-- The start time that makes a deployment fail at every block
(`BIP9Deployment::NEVER_ACTIVE`, `consensus/params.h:68`). -/
def neverActive : Int := -2

/-- The timeout of a deployment that never times out, the largest `int64_t`
(`BIP9Deployment::NO_TIMEOUT`, `consensus/params.h:57`). -/
def noTimeout : Int := 2 ^ 63 - 1

/-- The tip-first list of the parent of period `k`: the chain cut down to the
block at height `k * period - 1` and its ancestors. -/
def periodParent (c : ThresholdChecker) (chain : List BlockHeader) (k : Nat) :
    List BlockHeader :=
  chain.drop (chain.length - k * c.period)

/-- The number of the `period` blocks ending at the head of `parent` that
signal (`versionbits.cpp:68-75`). -/
def signalCount (c : ThresholdChecker) (parent : List BlockHeader) : Nat :=
  (parent.take c.period).countP c.condition

/-- The transition at the last block of a period, the `switch` of
`GetStateFor` (`versionbits.cpp:59-95`): from the previous period's `state`,
given that period's tip-first list `parent` and the height `nextHeight` of
the block after it. -/
def step (c : ThresholdChecker) (state : ThresholdState) (parent : List BlockHeader)
    (nextHeight : Nat) : ThresholdState :=
  match state with
  | .defined => if c.beginTime ≤ (medianTimePast parent : Int) then .started else .defined
  | .started =>
    if c.threshold ≤ c.signalCount parent then .lockedIn
    else if c.endTime ≤ (medianTimePast parent : Int) then .failed
    else .started
  | .lockedIn => if c.minActivationHeight ≤ nextHeight then .active else .lockedIn
  | .active => .active
  | .failed => .failed

/-- The state of the blocks of period `k` (heights `k * period` to
`k * period + period - 1`), computed as `GetStateFor` computes it with an
empty cache (`versionbits.cpp:27-99`), for a chain whose start time is not
one of the special values. -/
def stateForPeriod (c : ThresholdChecker) (chain : List BlockHeader) : Nat → ThresholdState
  | 0 => .defined
  | k + 1 =>
    if (medianTimePast (c.periodParent chain (k + 1)) : Int) < c.beginTime then .defined
    else c.step (c.stateForPeriod chain k) (c.periodParent chain (k + 1)) ((k + 1) * c.period)

/-- `GetStateFor`: the state of the block after the head of the tip-first
chain `chain` (`versionbits.cpp:9-100`). -/
def stateFor (c : ThresholdChecker) (chain : List BlockHeader) : ThresholdState :=
  if c.beginTime = alwaysActive then .active
  else if c.beginTime = neverActive then .failed
  else c.stateForPeriod chain (chain.length / c.period)

/-- The earliest period `j ≤ k`, with `j ≥ 1`, such that periods `j` to `k`
all have state `state`, found by stepping back from `k` as
`GetStateSinceHeightFor` does (`versionbits.cpp:163-168`). -/
def sincePeriod (c : ThresholdChecker) (chain : List BlockHeader) (state : ThresholdState) :
    Nat → Nat
  | 0 => 0
  | 1 => 1
  | j + 2 => if c.stateForPeriod chain (j + 1) = state then c.sincePeriod chain state (j + 1)
    else j + 2

/-- `GetStateSinceHeightFor`: the height from which the block after the head
of `chain` has had its state (`versionbits.cpp:140-173`). -/
def stateSinceHeightFor (c : ThresholdChecker) (chain : List BlockHeader) : Nat :=
  if c.beginTime = alwaysActive ∨ c.beginTime = neverActive then 0
  else
    let state := c.stateForPeriod chain (chain.length / c.period)
    if state = .defined then 0
    else c.sincePeriod chain state (chain.length / c.period) * c.period

/-! ## Special start times -/

/-- With the start time `ALWAYS_ACTIVE`, every block is `active`. -/
theorem stateFor_of_alwaysActive {c : ThresholdChecker} (h : c.beginTime = alwaysActive)
    (chain : List BlockHeader) : c.stateFor chain = .active := by
  simp [stateFor, h]

/-- With the start time `NEVER_ACTIVE`, every block is `failed`. -/
theorem stateFor_of_neverActive {c : ThresholdChecker} (h : c.beginTime = neverActive)
    (chain : List BlockHeader) : c.stateFor chain = .failed := by
  simp [stateFor, h, alwaysActive, neverActive]

/-- With a start time other than the two special values, the genesis block
(the empty chain of parents) is `defined`. -/
theorem stateFor_nil {c : ThresholdChecker} (h₁ : c.beginTime ≠ alwaysActive)
    (h₂ : c.beginTime ≠ neverActive) : c.stateFor [] = .defined := by
  simp [stateFor, h₁, h₂, stateForPeriod]

/-! ## Periods -/

/-- Cutting `n` blocks off the tip of a chain does not change the parent of a
period that the shorter chain still contains. -/
theorem periodParent_drop (c : ThresholdChecker) (chain : List BlockHeader) {n k : Nat}
    (hk : k * c.period ≤ (chain.drop n).length) :
    c.periodParent (chain.drop n) k = c.periodParent chain k := by
  simp only [periodParent, List.drop_drop, List.length_drop] at hk ⊢
  by_cases hn : n ≤ chain.length
  · congr 1
    omega
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

/-- The state of period `k` depends only on the chain up to that period's
parent: an earlier tip `chain.drop n` of the same chain that still contains
the parent gives the same state. -/
theorem stateForPeriod_drop (c : ThresholdChecker) (chain : List BlockHeader) {n : Nat} :
    (k : Nat) → k * c.period ≤ (chain.drop n).length →
      c.stateForPeriod (chain.drop n) k = c.stateForPeriod chain k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k * c.period ≤ (chain.drop n).length :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hk
    simp only [stateForPeriod, periodParent_drop c chain hk, stateForPeriod_drop c chain k hk']

private theorem div_sub_of_le_mod {a b n : Nat} (h : n ≤ a % b) : (a - n) / b = a / b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have ha : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have hsub : a - n = (a % b - n) + b * (a / b) := by omega
  rw [hsub, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by have := Nat.mod_lt a hb; omega)]
  simp

/-- Every block of a period has the same state: cutting off at most
`chain.length % period` blocks from the tip, which stays within the period
of the block after the tip, does not change the state. -/
theorem stateFor_drop_of_le_mod (c : ThresholdChecker) (chain : List BlockHeader) {n : Nat}
    (hn : n ≤ chain.length % c.period) : c.stateFor (chain.drop n) = c.stateFor chain := by
  have hdiv : (chain.drop n).length / c.period = chain.length / c.period := by
    rw [List.length_drop]
    exact div_sub_of_le_mod hn
  unfold stateFor
  rw [hdiv, stateForPeriod_drop c chain _ (by rw [← hdiv]; exact Nat.div_mul_le_self _ _)]

/-! ## Terminal states -/

/-- The transition keeps `active`. -/
theorem step_active (c : ThresholdChecker) (parent : List BlockHeader) (nextHeight : Nat) :
    c.step .active parent nextHeight = .active := rfl

/-- The transition keeps `failed`. -/
theorem step_failed (c : ThresholdChecker) (parent : List BlockHeader) (nextHeight : Nat) :
    c.step .failed parent nextHeight = .failed := rfl

/-- A period whose state is not `defined` is not period 0, and the median time
past of its parent is at or after the start time. -/
theorem start_le_of_stateForPeriod_ne_defined (c : ThresholdChecker) (chain : List BlockHeader)
    {k : Nat} (h : c.stateForPeriod chain k ≠ .defined) :
    0 < k ∧ c.beginTime ≤ (medianTimePast (c.periodParent chain k) : Int) := by
  cases k with
  | zero => exact absurd rfl h
  | succ k =>
    refine ⟨Nat.succ_pos k, ?_⟩
    by_contra hlt
    exact h (by simp [stateForPeriod, lt_of_not_ge hlt])

private theorem timestampsAfterMedian_drop :
    (n : Nat) → {headers : List BlockHeader} → TimestampsAfterMedian headers →
      TimestampsAfterMedian (headers.drop n)
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, _ :: _, h => timestampsAfterMedian_drop n h.2

/-- On a chain satisfying `time-too-old`, the median time past of an earlier
period's parent is at most that of a later one's. -/
theorem medianTimePast_periodParent_le (c : ThresholdChecker) {chain : List BlockHeader}
    (ht : TimestampsAfterMedian chain) {k k' : Nat} (hk : k ≤ k') :
    medianTimePast (c.periodParent chain k) ≤ medianTimePast (c.periodParent chain k') := by
  have hsplit : c.periodParent chain k' =
      (c.periodParent chain k').take
          ((chain.length - k * c.period) - (chain.length - k' * c.period)) ++
        c.periodParent chain k := by
    have hle : k * c.period ≤ k' * c.period := Nat.mul_le_mul_right _ hk
    conv_lhs => rw [← List.take_append_drop
      ((chain.length - k * c.period) - (chain.length - k' * c.period))
      (c.periodParent chain k')]
    congr 1
    simp only [periodParent, List.drop_drop]
    congr 1
    omega
  rw [hsplit]
  apply medianTimePast_le_of_timestampsAfterMedian
  rw [← hsplit]
  exact timestampsAfterMedian_drop _ ht

private theorem stateForPeriod_terminal_of_le (c : ThresholdChecker) {chain : List BlockHeader}
    (ht : TimestampsAfterMedian chain) (s : ThresholdState)
    (hs : ∀ parent nextHeight, c.step s parent nextHeight = s) (hne : s ≠ .defined) {k : Nat}
    (hk : c.stateForPeriod chain k = s) : (k' : Nat) → k ≤ k' → c.stateForPeriod chain k' = s
  | k', hle => by
    induction k', hle using Nat.le_induction with
    | base => exact hk
    | succ k' hle ih =>
      have hstart := (c.start_le_of_stateForPeriod_ne_defined chain (k := k) (hk ▸ hne)).2
      have hmono := c.medianTimePast_periodParent_le ht (k := k) (k' := k' + 1) (by omega)
      have hge : ¬ (medianTimePast (c.periodParent chain (k' + 1)) : Int) < c.beginTime := by
        omega
      simp only [stateForPeriod, hge, ite_false, ih, hs]

/-- On a chain satisfying `time-too-old`, once a period is `active`, every
later period is `active`. -/
theorem stateForPeriod_active_of_le (c : ThresholdChecker) {chain : List BlockHeader}
    (ht : TimestampsAfterMedian chain) {k k' : Nat} (hk : c.stateForPeriod chain k = .active)
    (hle : k ≤ k') : c.stateForPeriod chain k' = .active :=
  c.stateForPeriod_terminal_of_le ht .active (fun _ _ => rfl) (by decide) hk k' hle

/-- On a chain satisfying `time-too-old`, once a period is `failed`, every
later period is `failed`. -/
theorem stateForPeriod_failed_of_le (c : ThresholdChecker) {chain : List BlockHeader}
    (ht : TimestampsAfterMedian chain) {k k' : Nat} (hk : c.stateForPeriod chain k = .failed)
    (hle : k ≤ k') : c.stateForPeriod chain k' = .failed :=
  c.stateForPeriod_terminal_of_le ht .failed (fun _ _ => rfl) (by decide) hk k' hle

/-- On a chain satisfying `time-too-old`, the period after a `lockedIn` period
is `active` if its first height `(k + 1) * period` has reached the minimum
activation height, and `lockedIn` otherwise. -/
theorem stateForPeriod_succ_of_lockedIn (c : ThresholdChecker) {chain : List BlockHeader}
    (ht : TimestampsAfterMedian chain) {k : Nat} (hk : c.stateForPeriod chain k = .lockedIn) :
    c.stateForPeriod chain (k + 1) =
      if c.minActivationHeight ≤ (k + 1) * c.period then .active else .lockedIn := by
  have hstart := (c.start_le_of_stateForPeriod_ne_defined chain (k := k) (by rw [hk]; decide)).2
  have hmono := c.medianTimePast_periodParent_le ht (k := k) (k' := k + 1) (by omega)
  have hge : ¬ (medianTimePast (c.periodParent chain (k + 1)) : Int) < c.beginTime := by omega
  simp only [stateForPeriod, hge, ite_false, hk, step]

end ThresholdChecker

end BtcLean.Consensus
