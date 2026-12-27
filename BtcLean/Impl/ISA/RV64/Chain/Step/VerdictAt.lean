import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # The verdict on a block in the memory of Core on RV64

  A `BlockValidationState` has the mode, a code for the reason, and two texts. The mode is zero
  for a valid block and one for an invalid one.

  Checked claims:
  * `VerdictAt.since`: the object survives a step outside its ranges.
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

variable {p : Permissions} {H : Heap (Data p)} {a mode code : Word} {ts S : List (Word × Nat)}
  {m heap : Memory} {c : Nat}

/-- The object survives a step outside its ranges. -/
theorem VerdictAt.since (h : VerdictAt p H a mode code ts m) (step : Since H [] S c m heap)
    (own : H.Owned m a 72) (gap : ∀ q ∈ S, Apart q (a, 72)) : VerdictAt p H a mode code ts heap := by
  obtain ⟨object, mode, code, ⟨n, k, bs, cs, same, one, two, off⟩, apart⟩ := h
  have copy := step.copy own gap
  have first : Part (a + 8#64, 32) (a, 72) := .at_ (s := (a, 72)) 8#64 32 (Nat.le_of_ble_eq_true rfl)
  have second : Part (a + 40#64, 32) (a, 72) := .at_ (s := (a, 72)) 40#64 32 (Nat.le_of_ble_eq_true rfl)
  exact ⟨object, by rv_fact, by rv_fact, ⟨n, k, bs, cs, same,
    one.since step (own.field 8 32 (by decide)) fun q mem => (gap q mem).mono_right first,
    two.since step (own.field 40 32 (by decide)) fun q mem => (gap q mem).mono_right second, off⟩,
    apart⟩

end BtcLean.Impl.ISA.RV64.Chain
