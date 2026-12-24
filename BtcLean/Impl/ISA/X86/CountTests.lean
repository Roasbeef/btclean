import BtcLean.Impl.Btcd.RiscV.Machine
import BtcLean.Impl.ISA.Direct

/-!
  # Machine tests on small counts

  Core keeps prevector sizes in 32-bit fields and compares them with 28.
  The proofs state sizes as natural numbers.

  Checked claims:
  * A count below 2^32 survives a 32-bit move.
  * The unsigned and equality tests on two counts compare the numbers.
-/

namespace BtcLean.Impl.ISA.X86.Counts

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {n k : Nat}

/-- A 32-bit move keeps a small count. -/
theorem low (small : n < 2 ^ 32) : ((word n).truncate 32).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The number that a small count represents. -/
theorem value (small : n < 2 ^ 64) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- Two small counts are equal as words exactly if they are equal. -/
theorem same (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) : (word n == word k) = decide (n = k) := by
  by_cases h : n = k
  · simp [h]
  · have : word n ≠ word k := fun eq => h (by
      rw [← value hn, ← value hk, eq])
    simp [h, this]

/-- Adding counts. -/
theorem add (n k : Nat) : word n + word k = word (n + k) := by
  rw [word, word, word, BitVec.ofNat_add]

/-- The length of a range from its two ends. -/
theorem span (a : Word) (n : Nat) : a + word n - a = word n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- The same length after subtraction has become addition. -/
theorem distance (a : Word) (n : Nat) : a + (word n + -a) = word n := by
  rw [← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, span]

/-- The inline test compares a count with 28. -/
theorem inline (small : n < 2 ^ 64) :
    (decide (n < (28#64).toNat) || word n == 28#64) = decide (n ≤ 28) := by
  rw [same (k := 28) small (by decide), Bool.eq_iff_iff]
  simp
  omega

/-- The unsigned test against any small bound. -/
theorem upTo (small : n < 2 ^ 64) (bound : k < 2 ^ 64) :
    (decide (n < (BitVec.ofNat 64 k).toNat) || word n == BitVec.ofNat 64 k) = decide (n ≤ k) := by
  rw [show BitVec.ofNat 64 k = word k from rfl, same small bound, value bound, Bool.eq_iff_iff]
  simp
  omega

/-- The 32-bit form of the inline bound. -/
theorem low28 : BitVec.zeroExtend 64 (BitVec.truncate 32 28#64) = 28#64 := by decide

/-- A nonempty range has two different ends. -/
theorem differ (a : Word) (pos : 0 < n) (small : n < 2 ^ 64) : (a + word n == a) = false := by
  rw [beq_eq_false_iff_ne]
  intro eq
  have none : word n = 0#64 := by rw [← span a n, eq, BitVec.sub_self]
  have := value small
  rw [none] at this
  exact absurd this (by simpa using pos.ne)

/-- Removing the bias of an external length. -/
theorem unbias (n : Nat) : word (n + 29) + 18446744073709551587#64 = word n := by
  rw [← add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- A biased length is never inline. -/
theorem biased (n : Nat) : decide (n + 29 ≤ 28) = false := by simp

/-- Small counts survive sign extension from 32 bits. -/
theorem signed (small : n < 2 ^ 31) : ((word n).truncate 32).signExtend 64 = word n := by
  have low : ((word n).truncate 32).toNat = n := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, word, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_lt (by omega),
    BitVec.toInt_eq_toNat_of_lt (by rw [value (by omega)]; omega), low, value (by omega)]

/-- Halving a count by a shift. -/
theorem half (small : n < 2 ^ 64) : word n >>> 1 = word (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, value small, value (by omega), Nat.shiftRight_eq_div_pow, pow_one]

end BtcLean.Impl.ISA.X86.Counts
