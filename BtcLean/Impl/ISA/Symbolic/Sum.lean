import Mathlib.Tactic.Ring

/-!
  # Sums of 32-bit words packed into one numeral

  The rounds of a hash function add many words. A sum is kept as one numeral
  with a lane of 64 bits for each word. Lane `k` holds the coefficient of word
  `k`. One addition of numerals then adds all coefficients, and one mask
  reduces them all to 32 bits. The order of the additions leaves no trace, so
  equal sums are equal numerals.

  Checked claims:
  * Adding, scaling and masking packed sums computes the operation modulo 2^32.
  * A sum only depends on the words with a lane below its length.
-/

namespace BtcLean.Impl.ISA.Symbolic

/-- The low half of each of the first `l` lanes. -/
def lanes : Nat → Nat
  | 0 => 0
  | l + 1 => lanes l * 0x10000000000000000 + 0xffffffff

/-- The value of `l` lanes for the words from number `k` on. -/
def laneSum (ρ : Nat → BitVec 32) : Nat → Nat → Nat → BitVec 32
  | 0, _, _ => 0
  | l + 1, k, n => BitVec.ofNat 32 n * ρ k + laneSum ρ l (k + 1) (n / 0x10000000000000000)

variable {ρ σ : Nat → BitVec 32}

private theorem mask_low (l n : Nat) : n &&& lanes (l + 1) =
    (n / 0x10000000000000000 &&& lanes l) * 0x10000000000000000 + n % 0x100000000 := by
  have low : n % 0x100000000 < 0x10000000000000000 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lanes, Nat.testBit_and, show 0x10000000000000000 = 2 ^ 64 by decide,
    Nat.mul_comm (lanes l), Nat.mul_comm (n / 2 ^ 64 &&& lanes l),
    Nat.testBit_two_pow_mul_add _ (by decide) i, Nat.testBit_two_pow_mul_add _ low i]
  split
  · rw [show 0xffffffff = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one,
      show 0x100000000 = 2 ^ 32 by decide, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_and, Nat.testBit_div_two_pow, show i - 64 + 64 = i by omega]

private theorem masked (l n : Nat) :
    (n &&& lanes (l + 1)) / 0x10000000000000000 = n / 0x10000000000000000 &&& lanes l ∧
      (n &&& lanes (l + 1)) % 0x10000000000000000 = n % 0x100000000 := by
  have := mask_low l n
  omega

private theorem ofNat_low (n : Nat) :
    BitVec.ofNat 32 (n % 0x10000000000000000) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The mask reduces every coefficient and keeps the value. -/
theorem laneSum_mask (l k n : Nat) : laneSum ρ l k (n &&& lanes l) = laneSum ρ l k n := by
  induction l generalizing k n with
  | zero => rfl
  | succ l ih =>
    rw [laneSum, (masked l n).1, ih, ← ofNat_low, (masked l n).2, laneSum]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp

/-- The sum of two masked sums has the sum of the values. -/
theorem laneSum_add (l k a b : Nat) : laneSum ρ l k ((a &&& lanes l) + (b &&& lanes l)) =
    laneSum ρ l k a + laneSum ρ l k b := by
  induction l generalizing k a b with
  | zero => simp [laneSum]
  | succ l ih =>
    have ha := masked l a
    have hb := masked l b
    have high : ((a &&& lanes (l + 1)) + (b &&& lanes (l + 1))) / 0x10000000000000000 =
        (a / 0x10000000000000000 &&& lanes l) + (b / 0x10000000000000000 &&& lanes l) := by
      omega
    have low : BitVec.ofNat 32 ((a &&& lanes (l + 1)) + (b &&& lanes (l + 1))) =
        BitVec.ofNat 32 a + BitVec.ofNat 32 b := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [laneSum, high, low, ih, laneSum, laneSum, BitVec.add_mul]
    ac_rfl

/-- A masked sum times a factor of 32 bits has the product as its value. -/
theorem laneSum_scale (l k a c : Nat) (small : c < 0x100000000) :
    laneSum ρ l k ((a &&& lanes l) * c) = BitVec.ofNat 32 c * laneSum ρ l k a := by
  induction l generalizing k a with
  | zero => simp [laneSum]
  | succ l ih =>
    have split := mask_low l a
    have bound : a % 0x100000000 * c < 0x10000000000000000 :=
      lt_of_lt_of_le (Nat.mul_lt_mul'' (Nat.mod_lt _ (by decide)) small) (by decide)
    have whole : (a &&& lanes (l + 1)) * c =
        ((a / 0x10000000000000000 &&& lanes l) * c) * 0x10000000000000000 +
          a % 0x100000000 * c := by
      rw [split]
      ring
    have high : (a &&& lanes (l + 1)) * c / 0x10000000000000000 =
        (a / 0x10000000000000000 &&& lanes l) * c := by omega
    have low : BitVec.ofNat 32 ((a &&& lanes (l + 1)) * c) =
        BitVec.ofNat 32 a * BitVec.ofNat 32 c := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mul_mod, show (a &&& lanes (l + 1)) % 2 ^ 32 = a % 2 ^ 32 by omega]
    rw [laneSum, high, low, ih, laneSum, BitVec.mul_add]
    ac_rfl

/-- A numeral below 2^64 is a multiple of the first word. -/
theorem laneSum_small {l k n : Nat} (small : n < 0x10000000000000000) :
    laneSum ρ (l + 1) k n = BitVec.ofNat 32 n * ρ k := by
  have zero (l k : Nat) : laneSum ρ l k 0 = 0 := by
    induction l generalizing k with
    | zero => rfl
    | succ l ih => rw [laneSum, Nat.zero_div, ih]; simp
  rw [laneSum, Nat.div_eq_of_lt small, zero]
  simp

/-- One in lane `i` is word `i`. -/
theorem laneSum_unit {l i : Nat} (lt : i < l) (k : Nat) :
    laneSum ρ l k (1 <<< (64 * i)) = ρ (k + i) := by
  induction i generalizing l k with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lt)
    rw [laneSum_small (by decide)]
    exact BitVec.one_mul _
  | succ i ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := l) (by omega)
    have pow : 1 <<< (64 * (i + 1)) = 1 <<< (64 * i) * 0x10000000000000000 := by
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.mul_add, Nat.pow_add]
    have low : BitVec.ofNat 32 (1 <<< (64 * i) * 0x10000000000000000) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (by decide) _)
    rw [laneSum, pow, low, Nat.mul_div_cancel _ (by decide), ih (by omega)]
    rw [show k + 1 + i = k + (i + 1) by omega]
    simp

/-- The value only depends on the words with a lane in the numeral. -/
theorem laneSum_congr {j : Nat} {l k n : Nat} (same : ∀ i < j, ρ (k + i) = σ (k + i))
    (short : n < 1 <<< (64 * j)) : laneSum ρ l k n = laneSum σ l k n := by
  induction l generalizing j k n with
  | zero => rfl
  | succ l ih =>
    rcases j with _ | j
    · obtain rfl : n = 0 := by simpa using short
      have zero (τ : Nat → BitVec 32) (l k : Nat) : laneSum τ l k 0 = 0 := by
        induction l generalizing k with
        | zero => rfl
        | succ l ih => rw [laneSum, Nat.zero_div, ih]; simp
      rw [zero, zero]
    · have next : n / 0x10000000000000000 < 1 <<< (64 * j) := by
        rw [Nat.one_shiftLeft] at short ⊢
        rw [Nat.mul_add, Nat.pow_add] at short
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact short)
      rw [laneSum, laneSum, ih (j := j) (fun i lt => by
        have := same (i + 1) (by omega)
        rwa [show k + (i + 1) = k + 1 + i by omega] at this) next]
      have := same 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this]

/-- The number of lanes of every sum. -/
def capacity : Nat := 1024

/-- The value of a packed sum. Lane 0 belongs to word 0. -/
def sumValue (ρ : Nat → BitVec 32) (n : Nat) : BitVec 32 := laneSum ρ capacity 0 n

end BtcLean.Impl.ISA.Symbolic
