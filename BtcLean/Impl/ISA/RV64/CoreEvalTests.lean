import BtcLean.Impl.ISA.RV64.CoreCounts

/-!
  # Signed comparisons of small counts on RV64

  The code compares opcodes and lengths as signed numbers. Small counts
  are not negative, so the result is the same as for natural numbers.

  Checked claims:
  * The signed comparisons agree with the comparisons of the counts.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {n k : Nat}

/-- The signed value of a small count. -/
theorem word_int (small : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  have value : (BitVec.ofNat 64 n).toNat = n := X86.Counts.value (n := n) (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [value]; omega), value]

/-- A count is at most a bound. -/
theorem signedUpTo (small : n < 2 ^ 63) (bound : k < 2 ^ 63) :
    ((word n).toInt ≤ (BitVec.ofNat 64 k).toInt) = (n ≤ k) := by
  rw [word, word_int small, word_int bound, Int.ofNat_le]

/-- A count is more than a bound. -/
theorem signedOver (small : n < 2 ^ 63) (bound : k < 2 ^ 63) :
    ((BitVec.ofNat 64 k).toInt < (word n).toInt) = (k < n) := by
  rw [word, word_int small, word_int bound, Int.ofNat_lt]

/-- A count is less than a bound. -/
theorem signedUnder (small : n < 2 ^ 63) (bound : k < 2 ^ 63) :
    ((word n).toInt < (BitVec.ofNat 64 k).toInt) = (n < k) := by
  rw [word, word_int small, word_int bound, Int.ofNat_lt]

/-- A bound is at most a count. -/
theorem signedAtLeast (small : n < 2 ^ 63) (bound : k < 2 ^ 63) :
    ((BitVec.ofNat 64 k).toInt ≤ (word n).toInt) = (k ≤ n) := by
  rw [word, word_int small, word_int bound, Int.ofNat_le]

/-- A small count is not negative. -/
theorem signedNonneg (small : n < 2 ^ 63) : ((0#64 : Word).toInt ≤ (word n).toInt) = True := by
  rw [signedAtLeast (k := 0) small (by decide)]
  exact eq_true (Nat.zero_le n)

/-- A small count is not below zero. -/
theorem signedMinus (small : n < 2 ^ 63) : ((word n).toInt < (0#64 : Word).toInt) = False := by
  rw [signedUnder (k := 0) small (by decide)]
  exact eq_false (Nat.not_lt_zero n)

/-- Adding a constant to a small count with a 32-bit instruction. -/
theorem addSigned (small : n + k < 2 ^ 31) :
    ((word n + BitVec.ofNat 64 k).truncate 32).signExtend 64 = word (n + k) := by
  rw [show word n + BitVec.ofNat 64 k = word (n + k) from X86.Counts.add n k]
  exact X86.Counts.signed small

end BtcLean.Impl.ISA.RV64.CoreEval
