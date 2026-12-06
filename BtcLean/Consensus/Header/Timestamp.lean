import BtcLean.Consensus.Header.HeaderContext
import BtcLean.Consensus.Header.MedianTimePast
import BtcLean.Consensus.Rule
/-!
  # Header timestamp rules

  Bitcoin Core v28.0's `ContextualCheckBlockHeader` checks a header's
  timestamp twice (`src/validation.cpp:4182-4200`).

  `time-too-old` (lines 4182-4183) rejects a header whose time is at most the
  median time past of its parent, `pindexPrev->GetMedianTimePast()`.
  `HeaderContext.timeAfterMedianRule` requires the opposite: the header's
  time is strictly greater than `medianTimePast ctx.previous`. This is a
  property of the header and the chain below it.

  `time-too-new` (lines 4197-4200) rejects a header whose time is more than
  `MAX_FUTURE_BLOCK_TIME` (two hours, `src/chain.h:29`) after
  `NodeClock::now()`, the node's local clock. In v28.0 it is the local clock,
  not a network-adjusted time. The result depends on when and where the
  header is checked, so it is not a property of the chain: a header rejected
  now can be accepted later. `futureTimeRule` therefore takes the clock as an
  explicit input, in whole seconds since the epoch. Core compares the header's
  whole-second time against a clock with sub-second resolution; for an
  integer `t` and a real `r`, `t > r + 7200` holds exactly when
  `t > ⌊r⌋ + 7200`, so a clock truncated to whole seconds gives the same
  decision. That equivalence is argued here, not proved in Lean.

  The lines between the two checks (4185-4195) apply the BIP94 timewarp rule
  only when `enforce_BIP94` is set, which is testnet4 and regtest; mainnet
  does not set it. That rule is stated in `Header/Timewarp.lean` and is one
  of the rules of `headerRule`.

  When `previous` is empty the median time past is `0` (see
  `MedianTimePast.lean`), so `timeAfterMedianRule` asks only for a positive
  time. Core never evaluates that case.

  `TimestampsAfterMedian` states the rule for every header of a tip-first
  list that has a parent in the list. On a list that starts at genesis, each
  header's window is exactly Core's; on a list that starts higher, the
  lowest headers are checked against truncated windows.

  Checked claims:

  * `HeaderContext.timeAfterMedianRule_holds_iff`: the rule holds exactly
    when Core's `time-too-old` condition is false.
  * `futureTimeRule_holds_iff`: the rule holds exactly when Core's
    `time-too-new` condition is false for the given clock.
  * `futureTimeRule_holds_of_le`: a header accepted at one clock reading is
    accepted at every later reading.
  * `medianTimePast_le_of_timestampsAfterMedian`: along a header list that
    satisfies the timestamp rule, the median time past never decreases: a
    suffix of the list (an earlier tip) has median time past at most that of
    the whole list. This is the property that makes BIP113 time locks,
    which compare against the median time past, never become unsatisfied
    again as the chain grows. Block timestamps themselves are not monotone.
-/

namespace BtcLean.Consensus

/-- The furthest a header's time may be ahead of the node's clock, in
seconds: Core's `MAX_FUTURE_BLOCK_TIME = 2 * 60 * 60` (`src/chain.h:29`). -/
def maxFutureBlockTime : Nat := 2 * 60 * 60

/-! ## `time-too-old` -/

/-- The header's time is strictly greater than the median time past of its
parent and the parent's ancestors. -/
def HeaderContext.TimeAfterMedian (ctx : HeaderContext) : Prop :=
  medianTimePast ctx.previous < ctx.header.time.toNat

/-- Whether the header's time is after the median time past is decidable. -/
instance instDecidableTimeAfterMedian (ctx : HeaderContext) : Decidable ctx.TimeAfterMedian :=
  inferInstanceAs (Decidable (_ < _))

/-- The rule Core's `time-too-old` check enforces
(`src/validation.cpp:4182-4183`). -/
def HeaderContext.timeAfterMedianRule : Rule HeaderContext :=
  Rule.ofDecidable HeaderContext.TimeAfterMedian

/-- The timestamp rule holds exactly when Core's rejection condition
`block.GetBlockTime() <= pindexPrev->GetMedianTimePast()` is false. -/
theorem HeaderContext.timeAfterMedianRule_holds_iff (ctx : HeaderContext) :
    timeAfterMedianRule.Holds ctx ↔ ¬ ctx.header.time.toNat ≤ medianTimePast ctx.previous :=
  Nat.not_le.symm

/-! ## `time-too-new` -/

/-- The rule Core's `time-too-new` check enforces
(`src/validation.cpp:4197-4200`), over a clock reading in whole seconds and
a header: the header's time is at most the clock plus
`maxFutureBlockTime`. -/
def futureTimeRule : Rule (Nat × BlockHeader) :=
  Rule.ofDecidable fun input => input.2.time.toNat ≤ input.1 + maxFutureBlockTime

/-- The future-time rule holds at clock reading `now` exactly when Core's
rejection condition `block.Time() > now + MAX_FUTURE_BLOCK_TIME` is false. -/
theorem futureTimeRule_holds_iff (now : Nat) (header : BlockHeader) :
    futureTimeRule.Holds (now, header) ↔ ¬ now + 7200 < header.time.toNat := by
  simp [futureTimeRule, Rule.ofDecidable, maxFutureBlockTime]

/-- A header the future-time rule accepts at clock reading `now` is accepted
at every later reading `now'`. -/
theorem futureTimeRule_holds_of_le {now now' : Nat} {header : BlockHeader}
    (hle : now ≤ now') (h : futureTimeRule.Holds (now, header)) :
    futureTimeRule.Holds (now', header) := by
  simp only [futureTimeRule, Rule.ofDecidable] at h ⊢
  omega

/-! ## Monotone median time past -/

/-- Every header of a tip-first list that has a parent in the list has a
time strictly greater than the median time past of the headers below it. -/
def TimestampsAfterMedian : List BlockHeader → Prop
  | [] => True
  | header :: previous =>
    (previous ≠ [] → medianTimePast previous < header.time.toNat) ∧
      TimestampsAfterMedian previous

/-- Whether a header list satisfies the timestamp rule throughout is
decidable. -/
instance instDecidableTimestampsAfterMedian :
    (headers : List BlockHeader) → Decidable (TimestampsAfterMedian headers)
  | [] => inferInstanceAs (Decidable True)
  | _ :: previous =>
    haveI := instDecidableTimestampsAfterMedian previous
    inferInstanceAs (Decidable (_ ∧ _))

/-- If a tip-first header list `newer ++ older` satisfies the timestamp rule
throughout, the median time past of `older` (an earlier tip of the same
chain) is at most the median time past of the whole list. -/
theorem medianTimePast_le_of_timestampsAfterMedian :
    (newer older : List BlockHeader) → TimestampsAfterMedian (newer ++ older) →
      medianTimePast older ≤ medianTimePast (newer ++ older)
  | [], _, _ => le_rfl
  | header :: newer, older, h => by
    obtain ⟨hafter, hrest⟩ := h
    have ih := medianTimePast_le_of_timestampsAfterMedian newer older hrest
    by_cases hempty : newer ++ older = []
    · rw [List.append_eq_nil_iff] at hempty
      simp [hempty.2, medianTimePast, median]
    · exact ih.trans (medianTimePast_le_cons (hafter hempty))

end BtcLean.Consensus
