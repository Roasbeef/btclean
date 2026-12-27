import BtcLean.Impl.ISA.RV64.Parse.TakeSeal

/-!
  # Copies made word by word on RV64

  Checked claims:
  * `copy_word`: eight more bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {m heap : Memory} {a b dst src : Word} {n i : Nat}

/-- A word determines its bytes. -/
theorem word_byte (m : Memory) (a : Word) (lt : i < 8) :
    (readLE m a 8 >>> (8 * i)).truncate 8 = m (a + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;> simp [readLE]

/-- Eight more bytes. -/
theorem copy_word (h : Copy m heap dst src n) (same : readLE heap (dst + BitVec.ofNat 64 n) 8 =
    readLE m (src + BitVec.ofNat 64 n) 8) : Copy m heap dst src (n + 8) := by
  intro i lt
  by_cases old : i < n
  · exact h i old
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp old)
    have := congrArg (fun w : Word => (w >>> (8 * j)).truncate 8) same
    simp only [word_byte _ _ (by omega : j < 8)] at this
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]

end BtcLean.Impl.ISA.RV64.Parse
