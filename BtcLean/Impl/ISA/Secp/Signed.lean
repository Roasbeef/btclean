import BtcLean.Impl.ISA.Tape.Cone
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Std.Tactic.BVDecide
import Mathlib.Tactic.Ring

/-!
  # Numbers with sign and 128 bits in two words

  The modular inverse of libsecp256k1 adds products of signed words into numbers with 128 bits.

  Checked claims:
  * `wide_mul`: the two halves of a product of signed words are their product.
  * `wide_add`: the sum of two such numbers with a carry is their sum, if it fits.
  * `wide_shift`: the shift of such a number by 62 bits divides it by `2 ^ 62`.
  * `wide_acc`: the form of an addition in the compiled code.
  * `cancel62`: the multiple of the modulus that makes the low 62 bits zero.
  * `limbs62`: the limbs of a sum of products after a division by `2 ^ 62`.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape

/-- The number with the upper half `h` and the lower half `l`. -/
def wide128 (h l : Word) : Int := h.toInt * 2 ^ 64 + l.toNat

/-- The lower half is the number modulo `2 ^ 64`. -/
theorem wide128_low (h l : Word) : wide128 h l % 2 ^ 64 = l.toNat := by
  have := l.isLt
  unfold wide128
  omega

/-- The two halves of a product of signed words are their product. -/
theorem wide_mul (a b : Word) :
    wide128 (Binary.highSigned.apply a b) (a * b) = a.toInt * b.toInt := by
  have low : ((a * b).toNat : Int) = a.toInt * b.toInt % 2 ^ 64 := by
    rw [show a * b = BitVec.ofInt 64 (a.toInt * b.toInt) by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]]
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have bounds (x : Word) : -(2 ^ 63) ≤ x.toInt ∧ x.toInt < 2 ^ 63 :=
    ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩
  have size : |a.toInt * b.toInt| ≤ 2 ^ 63 * 2 ^ 63 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨(bounds a).1, (bounds a).2.le⟩)
      (abs_le.mpr ⟨(bounds b).1, (bounds b).2.le⟩) (abs_nonneg _) (by positivity)
  have high : (Binary.highSigned.apply a b).toInt = a.toInt * b.toInt / 2 ^ 64 := by
    change (BitVec.ofInt 64 (a.toInt * b.toInt / 2 ^ 64)).toInt = _
    have := abs_le.mp size
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  rw [wide128, high, low]
  omega

/-- The sum of two numbers in two words with the carry of the lower halves. -/
theorem wide_add {h l k m : Word}
    (fits : -(2 ^ 127) ≤ wide128 h l + wide128 k m ∧ wide128 h l + wide128 k m < 2 ^ 127) :
    wide128 (h + k + Binary.less.apply (l + m) m) (l + m) = wide128 h l + wide128 k m := by
  have carry : (Binary.less.apply (l + m) m).toNat = (l.toNat + m.toNat) / 2 ^ 64 := by
    change (bit (Nat.blt (l + m).toNat m.toNat)).toNat = _
    rw [BitVec.toNat_add]
    have := l.isLt
    have := m.isLt
    rcases Nat.lt_or_ge (l.toNat + m.toNat) (2 ^ 64) with small | large
    · rw [Nat.mod_eq_of_lt small, show Nat.blt (l.toNat + m.toNat) m.toNat = false by
        rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; omega, Nat.div_eq_of_lt small]
      rfl
    · rw [Nat.mod_eq_sub_mod large, Nat.mod_eq_of_lt (by omega),
        show Nat.blt (l.toNat + m.toNat - 2 ^ 64) m.toNat = true by
          rw [Nat.blt_eq]; omega]
      change 1 = _
      omega
  have low : (l + m).toNat = (l.toNat + m.toNat) % 2 ^ 64 := BitVec.toNat_add ..
  have split : ((l.toNat + m.toNat : Nat) : Int) =
      ((l + m).toNat : Int) + (Binary.less.apply (l + m) m).toNat * 2 ^ 64 := by
    rw [carry, low]
    omega
  generalize Binary.less.apply (l + m) m = c at split ⊢
  have small : c.toNat ≤ 1 := by
    have := l.isLt
    have := m.isLt
    have := (l + m).isLt
    omega
  have total : wide128 h l + wide128 k m =
      (h.toInt + k.toInt + c.toNat) * 2 ^ 64 + (l + m).toNat := by
    unfold wide128
    push_cast at split
    linear_combination split
  have range : -(2 ^ 63) ≤ h.toInt + k.toInt + c.toNat ∧ h.toInt + k.toInt + c.toNat < 2 ^ 63 := by
    have := (l + m).isLt
    omega
  have high : (h + k + c).toInt = h.toInt + k.toInt + c.toNat := by
    have one : c.toInt = c.toNat := by
      rw [BitVec.toInt_eq_toNat_of_lt]
      omega
    rw [BitVec.toInt_add, BitVec.toInt_add, one, Int.bmod_add_bmod, Int.bmod_eq_of_le] <;> omega
  rw [total, wide128, high]

/-- The shift of a number in two words by 62 bits. -/
theorem wide_shift (h l : Word) :
    wide128 (h.sshiftRight 62) (l >>> 62 ||| h <<< 2) = wide128 h l / 2 ^ 62 := by
  have low : (l >>> 62 ||| h <<< 2).toNat = l.toNat / 2 ^ 62 + h.toNat % 2 ^ 62 * 4 := by
    have split : (l >>> 62 ||| h <<< 2) = l >>> 62 + h <<< 2 := by
      symm
      exact BitVec.add_eq_or_of_and_eq_zero _ _ (by bv_decide)
    rw [split, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have := l.isLt
    have := h.isLt
    omega
  have high : (h.sshiftRight 62).toInt = h.toInt / 2 ^ 62 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  have signed : (h.toNat : Int) % 2 ^ 62 = h.toInt % 2 ^ 62 := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  rw [wide128, wide128, high, low]
  have := l.isLt
  push_cast
  omega

/-- One addition to a number in two words, in the form of the compiled code. The carry compares
the sum with either of its parts. -/
theorem wide_acc {H L h P lo c hi : Word} (low : lo = L + P)
    (carry : (c = bif lo.ult P then 1#64 else 0#64) ∨ c = bif lo.ult L then 1#64 else 0#64)
    (high : hi = H + h + c)
    (fits : -(2 ^ 127) ≤ wide128 H L + wide128 h P ∧ wide128 H L + wide128 h P < 2 ^ 127) :
    wide128 hi lo = wide128 H L + wide128 h P := by
  have same : c = Binary.less.apply (L + P) P := by
    rw [apply_less]
    rcases carry with h | h <;> rw [h, low]
    rw [show (L + P).ult L = (L + P).ult P by bv_decide]
  rw [high, low, same]
  exact wide_add fits

/-- The value of five limbs of 62 bits. -/
def value62 (a b c d e : Int) : Int :=
  a + 2 ^ 62 * b + 2 ^ 124 * c + 2 ^ 186 * d + 2 ^ 248 * e

/-- A word below `2 ^ 62` has the same value with and without sign. -/
theorem toInt_low62 (x : Word) :
    (x &&& 4611686018427387903#64).toInt = x.toNat % 2 ^ 62 ∧
      (x &&& 4611686018427387903#64).toNat = x.toNat % 2 ^ 62 := by
  have value : (x &&& 4611686018427387903#64).toNat = x.toNat % 2 ^ 62 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 62
  refine ⟨?_, value⟩
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]
  rfl

/-- One addition with bounds on the number and on what is added. -/
theorem wide_step {H L h P lo c hi : Word} {V W B C : Int} (prior : wide128 H L = V)
    (added : wide128 h P = W) (low : lo = L + P)
    (carry : (c = bif lo.ult P then 1#64 else 0#64) ∨ c = bif lo.ult L then 1#64 else 0#64)
    (high : hi = H + h + c) (one : -B ≤ V ∧ V ≤ B) (two : -C ≤ W ∧ W ≤ C)
    (room : B + C < 2 ^ 127) :
    wide128 hi lo = V + W ∧ -(B + C) ≤ V + W ∧ V + W ≤ B + C := by
  subst prior added
  refine ⟨wide_acc low carry high ⟨by omega, by omega⟩, by omega, by omega⟩

/-- A shift by 62 bits in the form of the compiled code. -/
theorem wide_top {H L a b lo hi : Word} {V B : Int} (prior : wide128 H L = V)
    (one : a = L >>> (62#64 &&& 63#64)) (two : b = H <<< (2#64 &&& 63#64))
    (low : lo = a ||| b ∨ lo = b ||| a) (high : hi = BitVec.sshiftRight' H (62#64 &&& 63#64))
    (bound : -B ≤ V ∧ V ≤ B) :
    wide128 hi lo = V / 2 ^ 62 ∧ -(B / 2 ^ 62 + 1) ≤ V / 2 ^ 62 ∧ V / 2 ^ 62 ≤ B / 2 ^ 62 + 1 := by
  have low' : lo = L >>> 62 ||| H <<< 2 := by
    have shifts : L >>> (62#64 &&& 63#64) = L >>> 62 ∧ H <<< (2#64 &&& 63#64) = H <<< 2 :=
      ⟨rfl, rfl⟩
    rw [shifts.1] at one
    rw [shifts.2] at two
    rcases low with h | h
    · rw [h, one, two]
    · rw [h, one, two, BitVec.or_comm]
  have high' : hi = H.sshiftRight 62 := high
  subst prior
  rw [low', high', wide_shift]
  exact ⟨rfl, by omega, by omega⟩

/-- A number in two words stays or gets one more addition, as a limb of the modulus is zero or
not. -/
theorem wide_skip {c m lo hi lo' hi' x y : Word} {V W : Int}
    (cond : c = bif m == 0#64 then 1#64 else 0#64) (low : x = bif c == 0#64 then lo' else lo)
    (high : y = bif c == 0#64 then hi' else hi) (old : wide128 hi lo = V)
    (new : wide128 hi' lo' = V + W) (none : m = 0#64 → W = 0) : wide128 y x = V + W := by
  by_cases zero : m = 0#64
  · subst zero
    rw [cond] at low high
    change x = lo at low
    change y = hi at high
    rw [low, high, old, none rfl, Int.add_zero]
  · rw [cond, beq_false_of_ne zero] at low high
    change x = lo' at low
    change y = hi' at high
    rw [low, high, new]

/-- The sign of a word as a mask. -/
theorem sign_mask (x y : Word) :
    (x &&& BitVec.sshiftRight' y (63#64 &&& 63#64)).toInt = if y.toInt < 0 then x.toInt else 0 := by
  have mask : x &&& BitVec.sshiftRight' y (63#64 &&& 63#64) =
      bif y.slt 0#64 then x else 0#64 := by
    change x &&& y.sshiftRight 63 = _
    bv_decide
  have sign : y.slt 0#64 = decide (y.toInt < 0) := rfl
  rw [mask, sign]
  by_cases h : y.toInt < 0
  · rw [ite_eq_left h, decide_eq_true h]
    rfl
  · rw [ite_eq_right h, decide_eq_false h]
    rfl

/-- The sum of two words with sign, if it is small. -/
theorem toInt_add_small {a b : Word} (low : -(2 ^ 63) ≤ a.toInt + b.toInt)
    (high : a.toInt + b.toInt < 2 ^ 63) : (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le] <;> omega

/-- The low 62 bits of a word with sign. -/
theorem low62 (x : Word) : (x &&& 4611686018427387903#64).toInt = x.toInt % 2 ^ 62 := by
  rw [(toInt_low62 x).1, BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- The bits of a word with sign from the bit 62 up. -/
theorem high62 (x : Word) :
    (BitVec.sshiftRight' x (62#64 &&& 63#64)).toInt = x.toInt / 2 ^ 62 := by
  change (x.sshiftRight 62).toInt = _
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

/-- The negation of a word under the sign of another word as a mask. -/
theorem sign_negate (x y : Word) (small : -(2 ^ 63) < x.toInt) :
    ((x ^^^ BitVec.sshiftRight' y (63#64 &&& 63#64)) -
      BitVec.sshiftRight' y (63#64 &&& 63#64)).toInt =
      if y.toInt < 0 then -x.toInt else x.toInt := by
  have mask : (x ^^^ BitVec.sshiftRight' y (63#64 &&& 63#64)) -
      BitVec.sshiftRight' y (63#64 &&& 63#64) = bif y.slt 0#64 then -x else x := by
    change (x ^^^ y.sshiftRight 63) - y.sshiftRight 63 = _
    bv_decide
  have sign : y.slt 0#64 = decide (y.toInt < 0) := rfl
  rw [mask, sign]
  by_cases h : y.toInt < 0
  · rw [ite_eq_left h, decide_eq_true h]
    change (-x).toInt = _
    have := BitVec.toInt_lt (x := x)
    rw [BitVec.toInt_neg, Int.bmod_eq_of_le] <;> omega
  · rw [ite_eq_right h, decide_eq_false h]
    rfl

/-- The multiple of the modulus that makes the low 62 bits zero. -/
theorem cancel62 {inv lo base prod sum part md : Word} {V m : Int} (one : prod = inv * lo)
    (two : sum = prod + base) (three : part = sum &&& 4611686018427387903#64)
    (four : md = base - part) (small : -(2 ^ 62) ≤ base.toInt ∧ base.toInt ≤ 2 ^ 62)
    (value : V % 2 ^ 64 = lo.toNat) (inverse : m * inv.toInt % 2 ^ 62 = 1) :
    base.toInt - 2 ^ 62 < md.toInt ∧ md.toInt ≤ base.toInt ∧ (V + m * md.toInt) % 2 ^ 62 = 0 := by
  have mask := toInt_low62 sum
  rw [← three] at mask
  have below := Nat.mod_lt sum.toNat (show 0 < 2 ^ 62 by decide)
  have result : md.toInt = base.toInt - part.toInt := by
    rw [four, BitVec.toInt_sub, Int.bmod_eq_of_le] <;> rw [mask.1] <;> omega
  have part_value : part.toInt = sum.toNat % 2 ^ 62 := mask.1
  refine ⟨by omega, by omega, ?_⟩
  -- the congruences modulo 2 ^ 62
  have word (x : Word) : (x.toNat : Int) ≡ x.toInt [ZMOD 2 ^ 62] := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · exact Int.ModEq.refl _
    · exact Int.modEq_iff_dvd.mpr ⟨-4, by omega⟩
  have low_ : V ≡ lo.toInt [ZMOD 2 ^ 62] := by
    refine Int.ModEq.trans ?_ (word lo)
    have : V ≡ (lo.toNat : Int) [ZMOD 2 ^ 64] := by
      unfold Int.ModEq
      rw [value]
      exact (Int.emod_eq_of_lt (by omega) (by have := lo.isLt; omega)).symm
    exact this.of_dvd (by decide)
  have sum_ : (sum.toNat : Int) ≡ inv.toInt * lo.toInt + base.toInt [ZMOD 2 ^ 62] := by
    have : (sum.toNat : Int) ≡ (inv.toNat : Int) * lo.toNat + base.toNat [ZMOD 2 ^ 62] := by
      have eq : sum.toNat = (inv.toNat * lo.toNat % 2 ^ 64 + base.toNat) % 2 ^ 64 := by
        rw [two, one, BitVec.toNat_add, BitVec.toNat_mul]
      have wrap (n : Nat) : ((n % 2 ^ 64 : Nat) : Int) ≡ n [ZMOD 2 ^ 62] := by
        refine Int.ModEq.of_dvd (show (2 ^ 62 : Int) ∣ 2 ^ 64 by decide) ?_
        push_cast
        exact Int.mod_modEq _ _
      rw [eq]
      refine (wrap _).trans ?_
      push_cast
      refine Int.ModEq.add_right _ ?_
      exact (Int.mod_modEq _ _).of_dvd (by decide)
    exact this.trans (((word inv).mul (word lo)).add (word base))
  have md_ : md.toInt ≡ -(inv.toInt * lo.toInt) [ZMOD 2 ^ 62] := by
    rw [result, part_value]
    have : (sum.toNat : Int) % 2 ^ 62 ≡ inv.toInt * lo.toInt + base.toInt [ZMOD 2 ^ 62] :=
      (Int.mod_modEq _ _).trans sum_
    have diff := (Int.ModEq.refl (n := 2 ^ 62) base.toInt).sub this
    rwa [show base.toInt - (inv.toInt * lo.toInt + base.toInt) = -(inv.toInt * lo.toInt) by ring]
      at diff
  have unit : m * inv.toInt ≡ 1 [ZMOD 2 ^ 62] := by
    unfold Int.ModEq
    rw [inverse]
    rfl
  have total : V + m * md.toInt ≡ lo.toInt + -(1 * lo.toInt) [ZMOD 2 ^ 62] := by
    refine low_.add ?_
    refine (md_.mul_left m).trans ?_
    rw [show m * -(inv.toInt * lo.toInt) = -(m * inv.toInt * lo.toInt) by ring]
    exact (unit.mul_right _).neg
  rw [show lo.toInt + -(1 * lo.toInt) = 0 by ring] at total
  exact total

/-- The bounds of a product of two bounded numbers. -/
theorem mul_bounds {a b A B : Int} (one : -A ≤ a ∧ a ≤ A) (two : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have size : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr one) (abs_le.mpr two) (abs_nonneg _)
      ((abs_nonneg a).trans (abs_le.mpr one))
  exact abs_le.mp size

/-- The bound of a row of a matrix applied to two bounded numbers. -/
theorem row_bounds {u v f g K M : Int} (sum : |u| + |v| ≤ K) (one : |f| ≤ M) (two : |g| ≤ M) :
    -(K * M) ≤ u * f + v * g ∧ u * f + v * g ≤ K * M := by
  have size : |u * f + v * g| ≤ K * M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have pos : 0 ≤ M := (abs_nonneg f).trans one
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left one (abs_nonneg u))
      (mul_le_mul_of_nonneg_left two (abs_nonneg v))) ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right sum pos
  exact abs_le.mp size

/-- The lower half of a small number is the number. -/
theorem toInt_small {H L : Word} {V : Int} (prior : wide128 H L = V)
    (bound : -(2 ^ 63) ≤ V ∧ V < 2 ^ 63) : L.toInt = V := by
  subst prior
  have := L.isLt
  have := BitVec.le_toInt H
  have := BitVec.toInt_lt (x := H)
  rw [BitVec.toInt_eq_toNat_cond]
  unfold wide128 at bound ⊢
  split <;> omega

/-- The lower half after a shift by 62 bits, if the result is small. -/
theorem shifted_low {H L a b lo : Word} {V : Int} (prior : wide128 H L = V)
    (one : a = L >>> (62#64 &&& 63#64)) (two : b = H <<< (2#64 &&& 63#64))
    (low : lo = a ||| b ∨ lo = b ||| a)
    (bound : -(2 ^ 124 + 2 ^ 70) ≤ V ∧ V ≤ 2 ^ 124 + 2 ^ 70) : lo.toInt = V / 2 ^ 62 := by
  have shifted := wide_top (hi := BitVec.sshiftRight' H (62#64 &&& 63#64))
    (B := 2 ^ 124 + 2 ^ 70) prior one two low rfl bound
  exact toInt_small shifted.1 (by omega)

/-- A number with the lower half `x` is its limb of 62 bits and the carry. -/
theorem limb_split {V r : Int} {x : Word} (low : V % 2 ^ 64 = x.toNat)
    (rest : r = x.toNat % 2 ^ 62) : V = 2 ^ 62 * (V / 2 ^ 62) + r := by
  omega

/-- Five limbs of a sum of three rows of products, each with the carry of the one before it. The
first limb of the sum is zero and is left out. The sums are in the order of the compiled code. -/
theorem limbs62 {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 m0 m1 m2 m3 m4 c0 c1 c2 c3 r0 r1 r2 r3 r4 : Int}
    (zero : a0 + b0 + m0 = 2 ^ 62 * c0) (one : c0 + a1 + b1 + m1 = 2 ^ 62 * c1 + r0)
    (two : c1 + a2 + b2 + m2 = 2 ^ 62 * c2 + r1) (three : c2 + a3 + b3 + m3 = 2 ^ 62 * c3 + r2)
    (four : c3 + a4 + b4 + m4 = 2 ^ 62 * r4 + r3) :
    value62 r0 r1 r2 r3 r4 * 2 ^ 62 =
      value62 a0 a1 a2 a3 a4 + value62 b0 b1 b2 b3 b4 + value62 m0 m1 m2 m3 m4 := by
  unfold value62
  omega

/-- Five limbs after their carries have the same value. -/
theorem carried {c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 k0 k1 k2 k3 : Int} (h0 : c0 = d0 + 2 ^ 62 * k0)
    (h1 : c1 + k0 = d1 + 2 ^ 62 * k1) (h2 : c2 + k1 = d2 + 2 ^ 62 * k2)
    (h3 : c3 + k2 = d3 + 2 ^ 62 * k3) (h4 : d4 = c4 + k3) :
    value62 d0 d1 d2 d3 d4 = value62 c0 c1 c2 c3 c4 := by
  unfold value62
  omega

end BtcLean.Impl.ISA.Secp
