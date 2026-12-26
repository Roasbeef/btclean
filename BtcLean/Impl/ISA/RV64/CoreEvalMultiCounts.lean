import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode

/-!
  # Counts in the code of CHECKMULTISIG on RV64

  The code finds the number of stack elements from the two ends of the
  stack. It addresses an operand with a negative index from the end.

  Checked claims:
  * The quotient of the byte distance is the number of elements.
  * Sums and tests of small indices agree with those of numbers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

variable {n k : Nat}

/-- The exact division by 24. -/
theorem quotient (small : n ≤ 10000000) : (word (24 * n)).sshiftRight 3 * third = word n := by
  have := elements 0 (count := n) small
  rwa [show (0 : Word) + (word (24 * n) + -0) = word (24 * n) by simp] at this

/-- An index from the end of the stack. -/
theorem fromEnd (le : k ≤ n) : -word k + word n = word (n - k) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  rw [← X86.Counts.add, ← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add,
    Nat.add_sub_cancel_left]

/-- The same index with the operands in the other order. -/
theorem fromEnd' (le : k ≤ n) : word n + -word k = word (n - k) := by
  rw [BitVec.add_comm]
  exact fromEnd le

/-- The carry of the index computation shows that the index is in range. -/
theorem inRange (pos : 0 < k) (le : k ≤ n) (small : n < 2 ^ 32) :
    (word (n - k)).toNat < (-word k).toNat := by
  rw [X86.Counts.value (by omega), BitVec.toNat_neg, X86.Counts.value (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The same test against the number of elements. -/
theorem inRange' (pos : 0 < k) (le : k ≤ n) (small : n < 2 ^ 32) :
    (word (n - k)).toNat < (word n).toNat := by
  rw [X86.Counts.value (by omega), X86.Counts.value (by omega)]
  omega

/-- The next index from the end. -/
theorem nextEnd (k : Nat) : -word k + 18446744073709551615#64 = -word (k + 1) := by
  rw [← X86.Counts.add k 1, BitVec.neg_add, BitVec.sub_eq_add_neg]
  rfl

/-- One less. -/
theorem lessOne (pos : 0 < n) : word n + 18446744073709551615#64 = word (n - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [← X86.Counts.add, BitVec.add_assoc, show word 1 + 18446744073709551615#64 = 0 by decide,
    show word j + (0 : Word) = word j from BitVec.add_zero _]
  rfl

/-- Two distances from the end are equal exactly if the counts are equal. -/
theorem sameEnd (small : n < 2 ^ 32) (small' : k < 2 ^ 32) :
    (-word n == -word k) = decide (n = k) := by
  rw [← X86.Counts.same (show n < 2 ^ 64 by omega) (show k < 2 ^ 64 by omega), Bool.eq_iff_iff,
    beq_iff_eq, beq_iff_eq, BitVec.neg_inj]

/-- A small negative index in 32 bits. -/
theorem negative (small : k < 64) :
    BitVec.signExtend 64 (BitVec.truncate 32 (-word k)) = -word k := by
  interval_cases k <;> decide

/-- The sum of two small counts with a 32-bit instruction. -/
theorem sumLow (small : n + k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (word n + word k)) = word (n + k) := by
  rw [X86.Counts.add]
  exact X86.Counts.signed small

/-- The byte offset of a header from its index. -/
theorem headerOffset (n : Nat) : (word n <<< 1 + word n) <<< 3 = word (24 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, mul_comm 24 n]
  have each : ∀ x : Word, (x * BitVec.twoPow 64 1 + x) * BitVec.twoPow 64 3 = x * 24#64 := by
    intro x
    rw [show BitVec.twoPow 64 1 = (2 : Word) by decide,
      show BitVec.twoPow 64 3 = (8 : Word) by decide, show (24#64 : Word) = (2 + 1) * 8 by decide]
    ring
  rw [each]
  exact (BitVec.ofNat_mul ..).symm

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
