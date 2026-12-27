import BtcLean.Impl.ISA.RV64.Chain.Step.Moved
import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # The verdict on a block in the memory of Core on RV64

  A `BlockValidationState` has the mode, a code for the reason, and two texts. The mode is zero
  for a valid block and one for an invalid one.

  Checked claims:
  * `VerdictAt.pairwise`: the object and the blocks of its texts do not overlap.
  * `VerdictAt.since`: the object survives a step outside its ranges.
  * `StringAt.moved`, `VerdictAt.moved`: it survives a call of a function that owns other memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The ranges of the object at `a`. Its texts have the blocks `ts`. -/
abbrev verdictParts (a : Word) (ts : List (Word × Nat)) : List (Word × Nat) := (a, 72) :: ts

/-- The object at `a` has the given mode and the given code. -/
structure VerdictAt (p : Permissions) (H : Heap (Data p)) (a mode code : Word)
    (ts : List (Word × Nat)) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (a, 72)
  /-- The mode. -/
  mode : readLE m a 4 = mode
  /-- The code. -/
  code : readLE m (a + 4#64) 4 = code
  /-- The texts. -/
  texts : ∃ n k bs cs, ts = bs ++ cs ∧ StringAt p H (a + 8#64) n bs m ∧
    StringAt p H (a + 40#64) k cs m ∧ ∀ q ∈ bs, ∀ s ∈ cs, Apart q s
  /-- The blocks of the texts are apart from the object. -/
  apart : ∀ q ∈ ts, Apart (a, 72) q

variable {p : Permissions} {H : Heap (Data p)} {a mode code : Word}
  {ts bs rs news S : List (Word × Nat)} {m heap : Memory} {c n : Nat}

private theorem first_text : Part (a + 8#64, 32) (a, 72) :=
  .at_ (s := (a, 72)) 8#64 32 (Nat.le_of_ble_eq_true rfl)

private theorem second_text : Part (a + 40#64, 32) (a, 72) :=
  .at_ (s := (a, 72)) 40#64 32 (Nat.le_of_ble_eq_true rfl)

private theorem text_pairwise (h : StringAt p H a n bs m) : bs.Pairwise Apart := by
  obtain ⟨_, d, _, ⟨rfl, _⟩ | ⟨_, rfl, _⟩⟩ := h
  · exact .nil
  · exact List.pairwise_singleton _ _

/-- The object and the blocks of its texts do not overlap. -/
theorem VerdictAt.pairwise (h : VerdictAt p H a mode code ts m) :
    (verdictParts a ts).Pairwise Apart := by
  obtain ⟨_, _, _, ⟨_, _, bs, cs, rfl, one, two, off⟩, apart⟩ := h
  exact List.pairwise_cons.mpr ⟨apart, List.pairwise_append.mpr
    ⟨text_pairwise one, text_pairwise two, off⟩⟩

/-- The object survives a step outside its ranges. -/
theorem VerdictAt.since (h : VerdictAt p H a mode code ts m) (step : Since H [] S c m heap)
    (own : H.Owned m a 72) (gap : ∀ q ∈ S, Apart q (a, 72)) :
    VerdictAt p H a mode code ts heap := by
  obtain ⟨object, mode, code, ⟨n, k, bs, cs, same, one, two, off⟩, apart⟩ := h
  have copy := step.copy own gap
  exact ⟨object, by rv_fact, by rv_fact, ⟨n, k, bs, cs, same,
    one.since step (own.field 8 32 (by decide)) fun q mem => (gap q mem).mono_right first_text,
    two.since step (own.field 40 32 (by decide)) fun q mem => (gap q mem).mono_right second_text,
    off⟩, apart⟩

/-- A string survives a call of a function that owns other memory. -/
theorem StringAt.moved (h : StringAt p H a n bs m) (step : Moved H rs c m heap news)
    (own : H.Owned m a 32) (gap : ∀ r ∈ rs, Apart r (a, 32))
    (blocks : ∀ q ∈ bs, ∀ r ∈ rs, Apart r q) : StringAt p H a n bs heap := by
  obtain ⟨size, d, ptr, place⟩ := h
  have copy := step.copy own gap
  refine ⟨by rv_fact, d, by rv_fact, ?_⟩
  rcases place with short | ⟨cap, rfl, fit, small, room, nonzero, mine, live, off⟩
  · exact .inl short
  · exact .inr ⟨cap, rfl, fit, small, by rv_fact, nonzero, mine,
      step.blocks d _ (Nat.succ_pos cap) nonzero live (blocks _ (.head _)), off⟩

/-- So does the object. -/
theorem VerdictAt.moved (h : VerdictAt p H a mode code ts m) (step : Moved H rs c m heap news)
    (own : H.Owned m a 72) (gap : ∀ q ∈ verdictParts a ts, ∀ r ∈ rs, Apart r q) :
    VerdictAt p H a mode code ts heap := by
  obtain ⟨object, mode, code, ⟨n, k, bs, cs, same, one, two, off⟩, apart⟩ := h
  have copy := step.copy own (gap _ (.head _))
  have texts (q : Word × Nat) (mem : q ∈ bs ++ cs) : ∀ r ∈ rs, Apart r q :=
    gap q (.tail _ (same ▸ mem))
  exact ⟨object, by rv_fact, by rv_fact, ⟨n, k, bs, cs, same,
    one.moved step (own.field 8 32 (by decide)) (fun q mem =>
      (gap _ (.head _) q mem).mono_right first_text) fun q mem =>
        texts q (List.mem_append_left _ mem),
    two.moved step (own.field 40 32 (by decide)) (fun q mem =>
      (gap _ (.head _) q mem).mono_right second_text) fun q mem =>
        texts q (List.mem_append_right _ mem), off⟩, apart⟩

end BtcLean.Impl.ISA.RV64.Chain
