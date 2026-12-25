import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.PieceCopy

/-!
  # A word that gets its old value back

  Checked claims:
  * `Changes.restored`: a word that has its old value at the end is not a
    change, even if the code used its place in between.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A word with its old value at the end does not count as a change. -/
theorem Changes.restored {rs : List (Word × Nat)} {m heap : Memory} {a : Word}
    (keep : Changes ((a, 8) :: rs) m heap) (same : readLE heap a 8 = readLE m a 8) :
    Changes rs m heap := by
  intro x outside
  by_cases inside : (x - a).toNat < 8
  · have at_ : a + word (x - a).toNat = x := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← at_, ← readLE_byte heap a (by decide) inside, same, readLE_byte m a (by decide) inside]
  · exact keep x (List.forall_mem_cons.mpr ⟨by dsimp only; omega, outside⟩)

end BtcLean.Impl.ISA
