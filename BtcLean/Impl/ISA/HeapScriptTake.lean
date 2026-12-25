import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.HeapScriptMove

/-!
  # Moving a script object and clearing the old one

  A move assignment copies the 32 bytes of a script object and clears its
  source. The loads come first, so the stores may come in any order.

  Checked claims:
  * Each store adds its bytes to the copy.
  * The target object holds the same script and owns the same block.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {dst src data a v : Word} {cap n o w k : Nat} {bytes : List UInt8}
  {done : Nat → Prop}

/-- These bytes of the old object at `src` have reached the new one. -/
def Taken (m heap : Memory) (dst src : Word) (n : Nat) (done : Nat → Prop) : Prop :=
  ∀ j < n, done j → heap (dst + word j) = m (src + word j)

/-- Nothing has been copied yet. -/
theorem Taken.start : Taken m heap dst src n fun _ => False := fun _ _ none => none.elim

/-- A store of a loaded word adds its bytes. -/
theorem Taken.move (h : Taken m heap dst src n done) (small : w ≤ 8) (fit : o + w ≤ n)
    (short : n < 2 ^ 64) :
    Taken m (storeLE w heap (dst + word o) (readLE m (src + word o) w)) dst src n
      (fun j => done j ∨ o ≤ j ∧ j < o + w) := by
  intro j lt some
  have at_ : (dst + word j - (dst + word o)).toNat = (2 ^ 64 - o + j) % 2 ^ 64 := by
    rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, word, word, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  simp only [storeLE, at_]
  by_cases inside : o ≤ j ∧ j < o + w
  · have : (2 ^ 64 - o + j) % 2 ^ 64 = j - o := by omega
    rw [this, ite_eq_left (by omega), readLE_byte _ _ small (by omega), word, word,
      BitVec.add_assoc, ← BitVec.ofNat_add, show o + (j - o) = j by omega]
  · rw [ite_eq_right (by omega)]
    exact h j lt (some.resolve_right inside)

/-- A store elsewhere keeps the copied bytes. -/
theorem Taken.skip (h : Taken m heap dst src n done) (gap : Apart (a, k) (dst, n)) :
    Taken m (storeLE k heap a v) dst src n done := fun j lt some =>
  (storeLE_changes.byte (.single gap.reads) lt).trans (h j lt some)

/-- The new object holds the script. -/
theorem HeapScript.taken (h : HeapScript m src data cap bytes)
    (copy : Taken m heap dst src 32 done) (all : ∀ j < 32, done j)
    (keep : Changes [(dst, 32), (src, 32)] m heap) (apart : Apart (dst, 32) (src, 32))
    (gap : 28 < cap → Apart (dst, 32) (data, bytes.length) ∧ Apart (src, 32) (data, bytes.length)) :
    HeapScript heap dst (movedData dst data cap) cap bytes := by
  classical
  let mid : Memory := fun x => if Hits (src, 32) x then m x else heap x
  have copied : PieceCopy m mid dst src 32 fun _ => True := by
    refine ⟨fun x out => ?_, fun j lt _ => ?_⟩
    · by_cases old : Hits (src, 32) x
      · exact ite_eq_left old
      · refine (ite_eq_right old).trans (keep x (outside_iff.mpr ?_))
        simpa [old] using outside_iff.mp out
    · exact (ite_eq_right (apart _ (hits_offset lt))).trans (copy j lt (all j lt))
  have last : Changes [(src, 32)] mid heap := fun x out =>
    (ite_eq_right (by simpa using outside_iff.mp out)).symm
  refine (h.moved copied fun some => (gap some).1.reads).after last (.single apart.symm.reads) ?_
  refine .single ?_
  unfold movedData
  split
  · rename_i none
    have short : bytes.length ≤ 32 := by
      rcases h.form with ⟨short, -⟩ | ⟨some, -⟩ <;> omega
    exact (apart.symm.mono_right (.head short)).reads
  · rename_i some
    rcases h.form with ⟨-, -, none, -⟩ | ⟨large, -⟩
    · exact absurd none some
    · exact (gap large).2.reads

end BtcLean.Impl.ISA
