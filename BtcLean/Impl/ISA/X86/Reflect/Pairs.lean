import BtcLean.Impl.ISA.X86.Reflect.SettingFits
import BtcLean.Impl.ISA.X86.Wide.Limit

/-!
  # The memory ranges of a call on x86-64

  The conditions on the memory ranges of a run are about positions in a list.
  A caller has facts about the ranges themselves.

  Checked claims:

  * the facts of the caller give the conditions of the run
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Wide (reads writes user Within)

/-- Two ranges do not overlap if the run may store to one of them. -/
def Separate (A : Assignment) (s r : Shape) : Prop :=
  (s.writable || r.writable) = true → DisjointRead (s.start A) s.size (r.start A) r.size

variable {A : Assignment} {p : Permissions} {shapes : List Shape} {rs : List (Word × Nat)}

/-- The conditions for a run that may only store to the ranges `rs`. -/
theorem layout_within
    (use : ∀ s ∈ shapes, s.align = 1 ∧ Span (reads p) (s.start A) s.size ∧
      (s.writable = true → Span (writes p) (s.start A) s.size ∧ (s.start A, s.size) ∈ rs))
    (apart : shapes.Pairwise (Separate A)) :
    Layout A (user (p.limit (Within rs))) shapes := by
  constructor
  · intro i s at_
    obtain ⟨align, read, write⟩ := use s (List.mem_of_getElem? at_)
    refine ⟨read, fun w => ?_, by rw [align, Nat.mod_one]⟩
    obtain ⟨span, mem⟩ := write w
    exact Wide.span_within span mem (BitVec.add_zero _).symm (by omega)
  · intro i j s r at_ at' ne writable
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.mp at'
    rw [List.pairwise_iff_getElem] at apart
    rcases Nat.lt_or_gt_of_ne ne with less | more
    · exact apart i j lt lt' less (by rw [writable, Bool.true_or])
    · exact (apart j i lt' lt more (by rw [writable, Bool.or_true])).flip

/-- The ranges also have their places if the run may store to all writable bytes. -/
theorem _root_.BtcLean.Impl.ISA.Reflect.Layout.unlimited {part : Word → Prop}
    (layout : Layout A (user (p.limit part)) shapes) : Layout A (user p) shapes := by
  refine ⟨fun i s at_ => ?_, layout.apart⟩
  obtain ⟨read, write, align⟩ := layout.fits i s at_
  exact ⟨read, fun w => ⟨(write w).1, fun j lt => ⟨((write w).2 j lt).1, ((write w).2 j lt).2.1⟩⟩,
    align⟩

end BtcLean.Impl.ISA.X86.Reflect
