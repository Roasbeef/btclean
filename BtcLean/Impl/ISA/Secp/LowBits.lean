import BtcLean.Impl.ISA.Secp.Signed
import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Bitwise

/-!
  # The low bits that decide the division steps

  The loop of the modular inverse keeps only the low bits of `f` and `g` in registers.

  Checked claims:
  * `Low.halve`: a shift of the register goes with the division of the number.
  * `zeros_bounded`: the count of zeros of `g` with the bits from `i` up set.
  * `inverse4`, `inverse6`: the multiple of `f` that makes the low bits of `g` zero.
  * `loop_mask`, `cancelled`: the masked multiple still makes those bits zero.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The low `n` bits of the register are those of the number. -/
def Low (n : Nat) (x : Word) (m : Int) : Prop := (x.toNat : Int) % 2 ^ n = m % 2 ^ n

variable {n k z i : Nat} {x y : Word} {m a b : Int}

theorem Low.fewer (h : Low n x m) (le : k ≤ n) : Low k x m := by
  have dvd : (2 : Int) ^ k ∣ 2 ^ n := pow_dvd_pow 2 le
  unfold Low at *
  rw [← Int.emod_emod_of_dvd _ dvd, h, Int.emod_emod_of_dvd _ dvd]

theorem Low.neg (h : Low n x m) (le : n ≤ 64) : Low n (0#64 - x) (-m) := by
  have dvd : (2 : Int) ^ n ∣ 2 ^ 64 := pow_dvd_pow 2 le
  have value : ((0#64 - x).toNat : Int) = (-(x.toNat : Int)) % 2 ^ 64 := by
    have := x.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold Low at *
  rw [value, Int.emod_emod_of_dvd _ dvd]
  exact Int.ModEq.neg h

/-- The low bits of a sum with a product. -/
theorem Low.add_mul {c : Word} {d : Int} {w : Nat} (g : Low n x m) (f : Low n y d)
    (value : c.toNat = w) (le : n ≤ 64) : Low n (x + c * y) (m + w * d) := by
  have dvd : (2 : Int) ^ n ∣ 2 ^ 64 := pow_dvd_pow 2 le
  have sum : ((x + c * y).toNat : Int) = ((x.toNat : Int) + w * y.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, value, Nat.add_mod_mod]
    push_cast
    rfl
  unfold Low at *
  rw [sum, Int.emod_emod_of_dvd _ dvd]
  exact Int.ModEq.add g (Int.ModEq.mul_left _ f)

/-- A shift of the register goes with the division of the number. -/
theorem Low.halve (h : Low n x m) (le : z ≤ n) (reg : 2 ^ z ∣ x.toNat) (num : (2 : Int) ^ z ∣ m) :
    Low (n - z) (x >>> z) (m / 2 ^ z) := by
  obtain ⟨p, one⟩ := reg
  obtain ⟨q, two⟩ := num
  have value : (x >>> z).toNat = p := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, one,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos z)]
  have split : (2 : Int) ^ n = 2 ^ z * 2 ^ (n - z) := by
    rw [← pow_add, show z + (n - z) = n by omega]
  unfold Low at *
  rw [value, two, Int.mul_ediv_cancel_left _ (by positivity)]
  rw [one, two, split] at h
  push_cast at h
  rw [Int.mul_emod_mul_of_pos _ _ (by positivity), Int.mul_emod_mul_of_pos _ _ (by positivity)] at h
  exact Int.eq_of_mul_eq_mul_left (by positivity) h

/-- A divisor of the register that is no larger than its known bits divides the number. -/
theorem Low.dvd (h : Low n x m) (le : k ≤ n) (reg : 2 ^ k ∣ x.toNat) : (2 : Int) ^ k ∣ m := by
  have low := h.fewer le
  refine Int.dvd_of_emod_eq_zero (low.symm.trans (Int.emod_eq_zero_of_dvd ?_))
  exact_mod_cast reg

/-- An odd number has an odd low bit in the register. -/
theorem Low.odd (h : Low n x m) (some : 1 ≤ n) (reg : x.toNat % 2 = 1) : m % 2 = 1 := by
  have low : (x.toNat : Int) % 2 = m % 2 := by simpa [Low] using h.fewer some
  omega

theorem Low.odd_register (h : Low n x m) (some : 1 ≤ n) (num : m % 2 = 1) : x.toNat % 2 = 1 := by
  have low : (x.toNat : Int) % 2 = m % 2 := by simpa [Low] using h.fewer some
  omega

/-- The count of zeros of a number with all bits from `i` up set. It is at most `i`, and below `i`
it is the count of zeros of the number. -/
theorem zeros_bounded (small : i < 64) (div : 2 ^ z ∣ (18446744073709551615#64 <<< i ||| x).toNat)
    (odd : (18446744073709551615#64 <<< i ||| x).toNat / 2 ^ z % 2 = 1) :
    z ≤ i ∧ 2 ^ z ∣ x.toNat ∧ (z < i → x.toNat / 2 ^ z % 2 = 1) := by
  have bit (j : Nat) (le : j ≤ i) : (18446744073709551615#64 <<< i ||| x).toNat.testBit j =
      (decide (j = i) || x.toNat.testBit j) := by
    rw [BitVec.toNat_or, Nat.testBit_or, BitVec.testBit_toNat, BitVec.testBit_toNat,
      BitVec.getLsbD_shiftLeft]
    rcases lt_or_eq_of_le le with lt | rfl
    · simp [lt, show ¬j = i by omega, show j < 64 by omega]
    · simp [small]
  generalize (18446744073709551615#64 <<< i ||| x).toNat = y at div odd bit
  have le : z ≤ i := by
    by_contra more
    have whole : 2 ^ (i + 1) ∣ y := (pow_dvd_pow 2 (by omega)).trans div
    have zero : y.testBit i = false := by
      obtain ⟨c, rfl⟩ := whole
      rw [Nat.testBit_two_pow_mul]
      simp
    rw [bit i le_rfl] at zero
    simp at zero
  have same : y % 2 ^ i = x.toNat % 2 ^ i := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases lt : j < i
    · rw [bit j lt.le]
      simp [show ¬j = i by omega]
    · simp [lt]
  have part : (2 : Nat) ^ z ∣ 2 ^ i := pow_dvd_pow 2 le
  refine ⟨le, ?_, fun lt => ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd _ part, ← same, Nat.mod_mod_of_dvd _ part]
    exact Nat.mod_eq_zero_of_dvd div
  · have one : y.testBit z = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, odd, decide_eq_true_eq]
    rw [bit z lt.le] at one
    simp only [show ¬z = i by omega, decide_false, Bool.false_or] at one
    rwa [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at one

/-- The multiple of `f` that the loop uses when the numbers do not change places. -/
theorem inverse4 (f g : BitVec 4) (odd : f.toNat % 2 = 1) :
    g + -((f + (((f + 1) <<< 1) &&& 8#4)) * g) * f = 0 := by
  have unit : ∀ f : BitVec 4, f.toNat % 2 = 1 → (f + (((f + 1) <<< 1) &&& 8#4)) * f = 1 := by
    decide
  rw [show ∀ h : BitVec 4, g + -(h * g) * f = g - g * (h * f) from fun h => by ring,
    unit f odd]
  ring

/-- The multiple of `f` that the loop uses when the numbers change places. -/
theorem inverse6 (f g : BitVec 6) (odd : f.toNat % 2 = 1) : g + g * f * (f * f - 2) * f = 0 := by
  have square : ∀ f : BitVec 6, f.toNat % 2 = 1 → (f * f - 1) * (f * f - 1) = 0 := by decide
  rw [show g + g * f * (f * f - 2) * f = g * ((f * f - 1) * (f * f - 1)) by ring,
    square f odd]
  ring

/-- The low bits of a word with a mask. -/
theorem masked (x : Word) {c L : Nat} (le : c ≤ 64) :
    ((2 ^ L - 1) % 2 ^ 64 &&& (2 ^ c - 1) &&& x.toNat) = x.toNat % 2 ^ (min L (min c 64)) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases lt : x.toNat.testBit j
  · have : j < 64 := by
      by_contra high
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))] at lt
      exact Bool.false_ne_true lt
    simp only [lt, Bool.and_true]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp [lt]

/-- The mask of the loop: the low `L` bits. -/
theorem mask_low {L : Nat} (one : 1 ≤ L) (most : L ≤ 64) :
    18446744073709551615#64 >>> (64 - L) = BitVec.ofNat 64 (2 ^ L - 1) := by
  apply BitVec.eq_of_toNat_eq
  have pos := Nat.two_pow_pos L
  have le : 2 ^ L ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) most
  have value : (BitVec.ofNat 64 (2 ^ L - 1)).toNat = 2 ^ L - 1 :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  rw [value, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have split : 2 ^ 64 = 2 ^ L * 2 ^ (64 - L) := by
    rw [← pow_add, show L + (64 - L) = 64 by omega]
  change (2 ^ 64 - 1) / 2 ^ (64 - L) = 2 ^ L - 1
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, one_mul, split]
    have := Nat.two_pow_pos (64 - L)
    have : 1 ≤ 2 ^ (64 - L) := this
    omega
  · rw [show 2 ^ L - 1 + 1 = 2 ^ L by omega, ← split]
    omega

/-- A word with a small value after a sign extension from 32 bits. -/
theorem sext32_small (x : Word) (low : -(2 ^ 31) ≤ x.toInt) (high : x.toInt < 2 ^ 31) :
    BitVec.sshiftRight' (x <<< (32#64 &&& 63#64)) (32#64 &&& 63#64) = x := by
  have range : x.sle 0x7fffffff#64 = true ∧ (0xffffffff80000000#64).sle x = true := by
    constructor
    · rw [BitVec.sle_iff_toInt_le]
      change x.toInt ≤ 2147483647
      omega
    · rw [BitVec.sle_iff_toInt_le]
      change -2147483648 ≤ x.toInt
      omega
  change (x <<< 32).sshiftRight 32 = x
  obtain ⟨one, two⟩ := range
  bv_decide

/-- A sign extension from 32 bits keeps the low bits. -/
theorem sext32_low (x : Word) {k : Nat} (le : k ≤ 32) :
    (BitVec.sshiftRight' (x <<< (32#64 &&& 63#64)) (32#64 &&& 63#64)).setWidth k =
      x.setWidth k := by
  have all : ((x <<< 32).sshiftRight 32).setWidth 32 = x.setWidth 32 := by bv_decide
  change ((x <<< 32).sshiftRight 32).setWidth k = x.setWidth k
  rw [← BitVec.setWidth_setWidth_of_le _ le, all, BitVec.setWidth_setWidth_of_le _ le]

/-- A sum with a product in the range of words with sign. -/
theorem toInt_add_mul {a b c : Word} (low : -(2 ^ 63) ≤ a.toInt + b.toInt * c.toInt)
    (high : a.toInt + b.toInt * c.toInt < 2 ^ 63) :
    (a + b * c).toInt = a.toInt + b.toInt * c.toInt := by
  have eq : a + b * c = BitVec.ofInt 64 (a.toInt + b.toInt * c.toInt) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt,
      BitVec.ofInt_toInt]
  rw [eq, BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

/-- A shift to the left in the range of words with sign. -/
theorem toInt_shift {a : Word} {z : Nat} (low : -(2 ^ 63) ≤ a.toInt * 2 ^ z)
    (high : a.toInt * 2 ^ z < 2 ^ 63) : (a <<< z).toInt = a.toInt * 2 ^ z := by
  have eq : a <<< z = BitVec.ofInt 64 (a.toInt * 2 ^ z) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, BitVec.ofInt_toInt]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow, show ((2 : Int) ^ z) = ((2 ^ z : Nat) : Int) by push_cast; rfl,
      BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  rw [eq, BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

/-- The zero bits of a sum go to the multiple that the mask keeps. -/
theorem cancelled {w h f g : Word} {c k : Nat} (zero : (g + h * f).setWidth c = 0)
    (value : w.toNat = h.toNat % 2 ^ k) (le : k ≤ c) (wide : c ≤ 64) :
    2 ^ k ∣ (g + w * f).toNat := by
  have whole : (g.toNat + h.toNat * f.toNat) % 2 ^ c = 0 := by
    have := congrArg BitVec.toNat zero
    rwa [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod_mod,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 wide)] at this
  have dvd : 2 ^ k ∣ 2 ^ c := pow_dvd_pow 2 le
  have same : (g.toNat + w.toNat * f.toNat) % 2 ^ k = (g.toNat + h.toNat * f.toNat) % 2 ^ k := by
    rw [value]
    exact Nat.ModEq.add_left _ (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _))
  rw [Nat.dvd_iff_mod_eq_zero, BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (le.trans wide)), same, ← Nat.mod_mod_of_dvd _ dvd, whole,
    Nat.zero_mod]

/-- The mask of the loop applied to a word: the low `L` bits, and no more than `c` of them. -/
theorem loop_mask (x : Word) {L c : Nat} (one : 1 ≤ L) (most : L ≤ 62) (small : c ≤ 6) :
    (18446744073709551615#64 >>> ((64#64 - BitVec.ofNat 64 L) &&& 63#64) &&&
      BitVec.ofNat 64 (2 ^ c - 1) &&& x).toNat = x.toNat % 2 ^ min L c := by
  have amount : (64#64 - BitVec.ofNat 64 L) &&& 63#64 = BitVec.ofNat 64 (64 - L) := by
    apply BitVec.eq_of_toNat_eq
    have sub : (64#64 - BitVec.ofNat 64 L).toNat = 64 - L := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [BitVec.toNat_and, sub, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  have shift : (BitVec.ofNat 64 (64 - L)).toNat = 64 - L :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  rw [amount, BitVec.ushiftRight_eq', shift, mask_low one (by omega), BitVec.toNat_and,
    BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have bound : 2 ^ c - 1 < 2 ^ 64 := by
    have : 2 ^ c ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) small
    omega
  rw [Nat.mod_eq_of_lt bound, masked x (by omega), show min c 64 = c by omega]

/-- A difference in the range of words with sign. -/
theorem toInt_sub_small {a b : Word} (low : -(2 ^ 63) ≤ a.toInt - b.toInt)
    (high : a.toInt - b.toInt < 2 ^ 63) : (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub, Int.bmod_eq_of_le] <;> omega

/-- A small number as a word with sign. -/
theorem toInt_count {n : Nat} (small : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega

/-- A word with a small number as its value with sign. -/
theorem eq_count {x : Word} {n : Nat} (value : x.toInt = n) : x = BitVec.ofNat 64 n := by
  have := x.isLt
  have small : n < 2 ^ 63 := by
    have := BitVec.toInt_lt (x := x)
    omega
  apply BitVec.eq_of_toInt_eq
  rw [value, toInt_count small]

end BtcLean.Impl.ISA.Secp
