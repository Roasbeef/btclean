import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.X86.InterpreterClassify

/-!
  # Counts in the code of CHECKMULTISIG on x86-64

  The code finds the number of stack elements from the two ends of the
  stack. It works with 32-bit counts and negative indices.

  Checked claims:
  * The quotient of the byte distance is the number of elements.
  * The signed and unsigned tests agree with the tests on numbers.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {n k : Nat}

/-- The exact division by 24 with a 64-bit product. -/
theorem quotient (small : n < 2 ^ 32) :
    (word (24 * n)).sshiftRight 3 * 12297829382473034411#64 = word n := by
  have := RV64.Eval.count 0 (n := n) (by omega)
  simpa [word] using this

/-- The same division with a 32-bit product. -/
theorem quotientLow (small : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 ((word (24 * n)).sshiftRight 3 *
      18446744072277895851#64)) = word n := by
  have whole := quotient small
  have low : ∀ x : Word, BitVec.truncate 32 (x * 18446744072277895851#64) =
      BitVec.truncate 32 (x * 12297829382473034411#64) := by
    intro x
    simp only [BitVec.truncate_eq_setWidth]
    rw [BitVec.setWidth_mul _ _ (by decide), BitVec.setWidth_mul _ _ (by decide)]
    exact congrArg (_ * ·) (by decide)
  rw [low, whole]
  exact Counts.low small

/-- The signed test of a small count against zero. -/
theorem signedZero (small : n < 2 ^ 31) :
    decide (((word n).truncate 32).toInt ≤ 0) = decide (n = 0) := by
  have := signedUpTo small (show 0 < 2 ^ 31 by decide)
  simp only [Nat.le_zero] at this
  exact this

/-- The signed test of two small counts. -/
theorem signedLess (small : n < 2 ^ 31) (small' : k < 2 ^ 31) :
    decide (((word k).truncate 32).toInt < ((word n).truncate 32).toInt) = decide (k < n) :=
  signedOver small small'

/-- A sum of two small counts fits in 32 bits. -/
theorem sumLow (small : n + k < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (word n + word k)) = word (n + k) := by
  rw [Counts.add]
  exact Counts.low small

/-- An index from the end of the stack. -/
theorem fromEnd (le : k ≤ n) : -word k + word n = word (n - k) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  rw [← Counts.add, ← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add,
    Nat.add_sub_cancel_left]

/-- The carry of the index computation shows that the index is in range. -/
theorem inRange (pos : 0 < k) (le : k ≤ n) (small : n < 2 ^ 32) :
    decide ((word (n - k)).toNat < (-word k).toNat) = true := by
  refine decide_eq_true ?_
  rw [Counts.value (by omega), BitVec.toNat_neg, Counts.value (by omega), Nat.mod_eq_of_lt]
  · omega
  · omega

/-- The same index and the same test with the operands in the other order. -/
theorem fromEnd' (le : k ≤ n) : word n + -word k = word (n - k) := by
  rw [BitVec.add_comm]
  exact fromEnd le

theorem inRange' (pos : 0 < k) (le : k ≤ n) (small : n < 2 ^ 32) :
    decide ((word (n - k)).toNat < (word n).toNat) = true := by
  refine decide_eq_true ?_
  rw [Counts.value (by omega), Counts.value (by omega)]
  omega

/-- The next index from the end. -/
theorem nextEnd (k : Nat) : -word k + 18446744073709551615#64 = -word (k + 1) := by
  rw [← Counts.add k 1, BitVec.neg_add, BitVec.sub_eq_add_neg]
  rfl

/-- One less in 32 bits. -/
theorem lessOne (pos : 0 < n) (small : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (word n + 18446744073709551615#64)) =
      word (n - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [← Counts.add, BitVec.add_assoc, show word 1 + 18446744073709551615#64 = 0 by decide,
    show word j + (0 : Word) = word j from BitVec.add_zero _]
  exact Counts.low (n := j) (by omega)

/-- Two distances from the end are equal exactly if the counts are equal. -/
theorem sameEnd (small : n < 2 ^ 32) (small' : k < 2 ^ 32) :
    (-word n == -word k) = decide (n = k) := by
  rw [← Counts.same (show n < 2 ^ 64 by omega) (show k < 2 ^ 64 by omega), Bool.eq_iff_iff,
    beq_iff_eq, beq_iff_eq, BitVec.neg_inj]

/-- A small negative index in 32 bits. -/
theorem negative (small : k < 64) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (-word k)))) = -word k := by
  interval_cases k <;> decide

/-- The byte offset of a header from its index. -/
theorem headerOffset (n : Nat) : (word n + word n <<< 1) <<< 3 = word (24 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, mul_comm 24 n]
  have each : ∀ x : Word, (x + x * BitVec.twoPow 64 1) * BitVec.twoPow 64 3 = x * 24#64 := by
    intro x
    rw [show BitVec.twoPow 64 1 = (2 : Word) by decide,
      show BitVec.twoPow 64 3 = (8 : Word) by decide, show (24#64 : Word) = (1 + 2) * 8 by decide]
    ring
  rw [each]
  exact (BitVec.ofNat_mul ..).symm

/-- The byte that says that the signature count is out of range. The code
sets it in a register whose upper bytes keep their old value. -/
def refusal (a k v : Word) : Word :=
  (a &&& ~~~255#64 |||
    if decide ((BitVec.truncate 32 k).toInt < (BitVec.truncate 32 v).toInt) = true
    then 1#64 else 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v))) >>>
        31 &&& 255#64

/-- The expression in the machine state. -/
theorem refusal_fold (a k v : Word) :
    (a &&& ~~~255#64 ||| if decide ((BitVec.truncate 32 k).toInt < (BitVec.truncate 32 v).toInt) =
      true then 1#64 else 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v))) >>>
          31 &&& 255#64 = refusal a k v := rfl

/-- A count that is negative or too large sets the byte. -/
theorem refusal_bad (a : Word) {k v : Word} (few : k ≤ 20#64) (bad : k < v)
    (int : (2147483648#64 + v) >>> 32 = 0#64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (refusal a k v)))) == 0#64) = false := by
  unfold refusal
  rw [show decide ((BitVec.truncate 32 k).toInt < (BitVec.truncate 32 v).toInt) =
    BitVec.slt (BitVec.truncate 32 k) (BitVec.truncate 32 v) from rfl]
  bv_decide

/-- A count in range clears it. -/
theorem refusal_good (a : Word) {k v : Word} (few : k ≤ 20#64) (good : v ≤ k) :
    BitVec.truncate 8 (refusal a k v) = 0#8 := by
  unfold refusal
  rw [show decide ((BitVec.truncate 32 k).toInt < (BitVec.truncate 32 v).toInt) =
    BitVec.slt (BitVec.truncate 32 k) (BitVec.truncate 32 v) from rfl]
  bv_decide

end BtcLean.Impl.ISA.X86.Interpreter.Multi
