import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.SameStore

/-!
  # A word that a step has stored

  Checked claims:
  * If the new value of a word is stored before a step, then the step itself
    keeps the word.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {a w : Word}
  {rs : List (Word × Nat)}

/-- Suppose that a step may change an 8-byte word and the ranges `rs`. If
the new word is stored first, the rest of the step changes only `rs`. -/
theorem keepsAfter (keep : H.Keeps ((a, 8) :: rs) m heap) (new : readLE heap a 8 = w)
    (own : H.Owned m a 8) (now : H.Owned heap a 8) : H.Keeps rs (storeLE 8 m a w) heap := by
  have back : H.taken (storeLE 8 m a w) = H.taken m :=
    (Heap.same (rs := [(a, 8)]) storeLE_changes (List.forall_mem_singleton.mpr own)).1
  intro x taken gap
  rw [back] at taken
  by_cases hit : (x - a).toNat < 8
  · constructor
    · have same := congrFun (store_same new) x
      simp only [storeLE, hit, ↓reduceIte] at same ⊢
      exact same.symm
    · have := now _ hit
      rwa [Heap.offset] at this
  · have := keep x taken (List.forall_mem_cons.mpr ⟨by simpa using hit, gap⟩)
    refine ⟨this.1.trans ?_, this.2⟩
    simp only [storeLE, hit, ↓reduceIte]

end BtcLean.Impl.ISA
