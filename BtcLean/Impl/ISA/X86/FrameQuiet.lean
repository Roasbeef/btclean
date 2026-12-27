import BtcLean.Impl.ISA.HeapQuiet
import BtcLean.Impl.ISA.X86.FrameState

/-!
  # Steps of a routine that also write private ranges on x86-64

  A lookup in the signature cache changes marks on which no caller relies.

  Checked claims:
  * Such a step keeps the local variables, the storage and the record of the
    changes since the entry.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs sp : Word} {A : FrameShape}
  {rest mine blocks rs os : List (Word × Nat)} {k : Nat} {vals : List (Word × Nat × Word)}

/-- A step that writes the frame, the ranges of the caller that the routine may
change, and ranges on which no caller relies. -/
theorem FrameState.quiet (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base fs A sp rest)
    (keep : H.Quiet (rs ++ spots sp os) m heap) (own : ∀ r ∈ rs, ∃ q ∈ rest, Part r q)
    (fit : A.Fits os) (gap : ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (fits : A.Fits (cellSlots vals)) :
    FrameState H S base start A sp rest mine k heap vals blocks := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine ⟨h.kept fixed keep.keeps (fun r mem => ?_) gap fits, h.work.quiet keep fun r mem => ?_,
    names, trail.quiet keep fun r mem => ?_, listed⟩
  · obtain ⟨q, mem, part⟩ := own r mem
    exact ⟨q, List.mem_append_left _ mem, part⟩
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, mem, part⟩ := own r mem
      exact part.trans (fixed.inside q mem)
    · exact fixed.stacked fit r mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, mem, part⟩ := own r mem
      exact ⟨q, List.mem_cons_of_mem _ mem, part⟩
    · exact ⟨A.range sp, List.mem_cons_self, A.slots fit r mem⟩

end BtcLean.Impl.ISA.X86
