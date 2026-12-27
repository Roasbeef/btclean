import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.RejectedState

/-!
# A recorded verdict after later steps

Checked claims:

* `RejectedState.since`: the verdict survives steps that leave the state object alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a code : Word} {m₀ m heap : Memory}
  {S : List (Word × Nat)} {k : Nat}

/-- The verdict survives steps that leave the state object alone. -/
theorem RejectedState.since (h : RejectedState p H a code m₀ m) (step : Since H [] S k m heap)
    (own : H.Owned m a 72) (gap : ∀ q ∈ S, Apart q (a, 72)) :
    RejectedState p H a code m₀ heap := by
  obtain ⟨mode, result, n, l, bs, cs, one, two, rest⟩ := h
  have copy := step.copy own gap
  have first : Part (a + 8#64, 32) (a, 72) := part_slice (by omega)
  have second : Part (a + 40#64, 32) (a, 72) := part_slice (by omega)
  exact ⟨by rv_fact, by rv_fact, n, l, bs, cs,
    one.since step (taken_part own first) fun q mem => (gap q mem).mono_right first,
    two.since step (taken_part own second) fun q mem => (gap q mem).mono_right second, rest⟩

end BtcLean.Impl.ISA.RV64.Chain
