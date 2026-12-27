import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # Shifts of numbers made of 32-bit words

  A shift by many bits moves whole words and then splits every word between
  two neighbors. Core and btcd compute the result word by word.

  Checked claims:
  * The bits of a sum of words are the bits of the words.
  * The words that the left shift collects are the words of the product with a
    power of two, below 2^256.
-/

namespace BtcLean.Impl.ISA.Symbolic

variable {w : Nat → Nat} {v : Nat → BitVec 32} {k t i j n : Nat}

/-- The bits of a sum of words. -/
theorem total_testBit (h : ∀ i < n, w i < 2 ^ 32) (b : Nat) :
    (total w n).testBit b = (decide (b < 32 * n) && (w (b / 32)).testBit (b % 32)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have low := total_lt fun i lt => h i (Nat.lt_succ_of_lt lt)
    rw [total, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ low]
    split_ifs with lt
    · rw [ih fun i lt => h i (by omega), decide_eq_true lt, decide_eq_true (by omega)]
    · by_cases top : b < 32 * (n + 1)
      · rw [decide_eq_true top, Bool.true_and, show b / 32 = n by omega,
          show b % 32 = b - 32 * n by omega]
      · rw [decide_eq_false top, Bool.false_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (h n (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Word `j` of the left shift by `32 * k + t` bits after the first `i` words of
the number were added. -/
def leftPart (v : Nat → BitVec 32) (k t i j : Nat) : BitVec 32 :=
  (if k ≤ j ∧ j - k < i then v (j - k) <<< t else 0#32) |||
    (if k + 1 ≤ j ∧ j - (k + 1) < i ∧ t ≠ 0 then v (j - (k + 1)) >>> (32 - t) else 0#32)

/-- Nothing was added. -/
theorem leftPart_zero (v : Nat → BitVec 32) (k t j : Nat) : leftPart v k t 0 j = 0#32 := by
  simp [leftPart]

/-- The low half of word `i`. -/
theorem leftPart_low (v : Nat → BitVec 32) (k t i : Nat) :
    leftPart v k t (i + 1) (k + i) = v i <<< t ||| leftPart v k t i (k + i) := by
  simp only [leftPart, Nat.le_add_right, Nat.add_sub_cancel_left, Nat.lt_succ_self, Nat.lt_irrefl,
    and_false, and_true, ite_true, ite_false, BitVec.zero_or]
  congr 1
  refine if_congr ?_ rfl rfl
  omega

/-- The high half of word `i`. -/
theorem leftPart_high (v : Nat → BitVec 32) (k i : Nat) (pos : t ≠ 0) :
    leftPart v k t (i + 1) (k + i + 1) = leftPart v k t i (k + i + 1) ||| v i >>> (32 - t) := by
  have e : k + i + 1 - (k + 1) = i := by omega
  simp only [leftPart, e]
  rw [ite_eq_right (c := k ≤ k + i + 1 ∧ k + i + 1 - k < i + 1) (by omega),
    ite_eq_right (c := k ≤ k + i + 1 ∧ k + i + 1 - k < i) (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega), BitVec.or_self, BitVec.zero_or]

/-- Word `i` does not reach the other words. -/
theorem leftPart_other (v : Nat → BitVec 32) (k t i : Nat) (low : j ≠ k + i)
    (high : j = k + i + 1 → t = 0) : leftPart v k t (i + 1) j = leftPart v k t i j := by
  simp only [leftPart]
  congr 1
  · exact if_congr (by omega) rfl rfl
  · refine if_congr ?_ rfl rfl
    by_cases eq : j = k + i + 1
    · simp [high eq]
    · omega

/-- The collected words form the shifted number. -/
theorem leftPart_total (v : Nat → BitVec 32) (k : Nat) (lt : t < 32) :
    total (fun j => (leftPart v k t n j).toNat) n =
      total (fun j => (v j).toNat) n * 2 ^ (32 * k + t) % 2 ^ (32 * n) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [total_testBit fun i _ => (leftPart v k t n i).isLt, Nat.testBit_mod_two_pow,
    Nat.testBit_mul_two_pow, total_testBit fun i _ => (v i).isLt]
  by_cases top : b < 32 * n
  · rw [decide_eq_true top, Bool.true_and, Bool.true_and, BitVec.testBit_toNat, leftPart,
      BitVec.getLsbD_or]
    have c : b % 32 < 32 := Nat.mod_lt _ (by decide)
    by_cases le : 32 * k + t ≤ b
    · rw [decide_eq_true le, Bool.true_and, decide_eq_true (by omega), Bool.true_and,
        BitVec.testBit_toNat, ite_eq_left (by omega), BitVec.getLsbD_shiftLeft, decide_eq_true c,
        Bool.true_and]
      by_cases split : b % 32 < t
      · rw [decide_eq_true split, Bool.not_true, Bool.false_and, Bool.false_or,
          ite_eq_left (by omega), BitVec.getLsbD_ushiftRight]
        congr 2 <;> omega
      · rw [decide_eq_false split, Bool.not_false, Bool.true_and]
        have high : (if k + 1 ≤ b / 32 ∧ b / 32 - (k + 1) < n ∧ t ≠ 0 then
            v (b / 32 - (k + 1)) >>> (32 - t) else 0#32).getLsbD (b % 32) = false := by
          split_ifs
          · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]
          · simp
        rw [high, Bool.or_false]
        congr 2 <;> omega
    · rw [decide_eq_false le, Bool.false_and, Bool.or_eq_false_iff]
      constructor
      · split_ifs with h
        · rw [BitVec.getLsbD_shiftLeft, decide_eq_true (by omega : b % 32 < t)]
          simp
        · simp
      · rw [ite_eq_right (by omega)]
        simp
  · simp [top]

end BtcLean.Impl.ISA.Symbolic
