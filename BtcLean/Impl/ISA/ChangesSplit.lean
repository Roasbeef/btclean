import BtcLean.Impl.ISA.Ranges

/-!
  # Changes in two steps

  Checked claims:
  * Changes in a list of ranges happen first in one range and then in the
    others, through a memory between them.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The first range changes before the others. -/
theorem Changes.split {r : Word × Nat} {rs : List (Word × Nat)} {m heap : Memory}
    (h : Changes (r :: rs) m heap) :
    ∃ mid, Changes [r] m mid ∧ Changes rs mid heap ∧ ∀ x, Hits r x → mid x = heap x := by
  classical
  refine ⟨fun x => if Hits r x then heap x else m x, fun x gap => ?_, fun x gap => ?_,
    fun x hit => ite_eq_left hit⟩
  · exact ite_eq_right (outside_iff.mp gap r (List.mem_singleton_self r))
  · by_cases hit : Hits r x
    · exact (ite_eq_left hit).symm
    · refine (h x (outside_iff.mpr (List.forall_mem_cons.mpr ⟨hit, outside_iff.mp gap⟩))).trans ?_
      exact (ite_eq_right hit).symm

end BtcLean.Impl.ISA
