import BtcLean.Impl.ISA.X86.CountTests

/-!
  # Arithmetic on counts in RV64 code of Core

  RV64 clears the high half of a register with two shifts. The 32-bit
  additions sign-extend their result.

  Checked claims:
  * Both patterns leave a small count unchanged.
  * Positions in a range can be compared by their indices.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {n : Nat}

/-- Two shifts keep a count below 2^32. -/
theorem shifts (small : n < 2 ^ 32) : word n <<< 32 >>> 32 = word n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, X86.Counts.value (by omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_shiftRight]

/-- The 32-bit shift right by one halves a small count. -/
theorem half_word (small : n < 2 ^ 31) :
    ((word n).truncate 32 >>> 1).signExtend 64 = word (n / 2) := by
  have eq : (word n).truncate 32 >>> 1 = (word (n / 2)).truncate 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, word, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [eq]
  exact X86.Counts.signed (by omega)

/-- Two positions in one range are equal when their indices are. -/
theorem same_place (a : Word) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    (a + word i == a + word j) = decide (i = j) := by
  rw [← X86.Counts.same hi hj, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by simpa using h, fun h => by rw [h]⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
