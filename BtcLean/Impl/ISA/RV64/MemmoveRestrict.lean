import BtcLean.Impl.ISA.RV64.MemmoveRuntime

/-!
  # Keeping additional RV64 memmove caller storage

  A caller may have more live memory than a downstream proof needs.
  A copy satisfying the larger frame also satisfies the smaller one
  as long as the source remains live.

  Checked claims:
  * Restriction preserves the same entry, arguments, response and final state.
-/

namespace BtcLean.Impl.ISA.RV64.Memmove

open BtcLean.Impl.Btcd.RiscV

variable {p : Permissions} {live more : Word → Prop} {response : State → Option State}
  {fn link sp src dst : Word} {n : Nat} {s t : State}

/-- A transfer keeps all bytes of a smaller live set while returning
the same destination and the very same copied bytes. -/
theorem Moved.restrict (h : Moved more n s t) (sub : ∀ a, live a → more a) :
    Moved live n s t :=
  ⟨⟨h.1.1, h.1.2.1, fun a ha => h.1.2.2 a (sub a ha)⟩, h.2⟩

/-- With the source still protected, a larger caller reservation can
be forgotten without changing any instruction or runtime response. -/
theorem Via.restrict (h : Via p more response fn link sp src dst n s t)
    (sub : ∀ a, live a → more a) (source : Span live src n) :
    Via p live response fn link sp src dst n s t := by
  obtain ⟨call, run, request, ret, top, dest, fromPtr, reply, moved⟩ := h
  obtain ⟨pc, even, linkOK, aligned, bulk, bound, count, read, _, write, free⟩ := request
  refine ⟨call, run, ⟨pc, even, linkOK, aligned, bulk, bound, count, read, ?_, write,
    free.mono (fun a clear ha => clear (sub a ha))⟩, ret, top, dest, fromPtr, reply,
    moved.restrict sub⟩
  rw [fromPtr]
  exact source

end BtcLean.Impl.ISA.RV64.Memmove
