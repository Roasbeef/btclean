import BtcLean.Impl.ISA.RV64.Chain.CompactWord
import BtcLean.Impl.ISA.RV64.Chain.Go.Limbs

/-!
  # The machine words of a compact encoding

  Checked claims:
  * `limb_word`: a number below `2 ^ 64` is the first word of its slice.
  * `left_amount` and `right_amount`: the amounts of the shifts.
  * `raw_small`, `raw_large` and `raw_shift`: the first mantissa of BigToCompact.
  * `top_bit`: the test of the sign bit of the mantissa.
  * `pack_zero`, `pack_low` and `pack_high`: the last word is the encoding of `getCompact`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus.Pow
open Go

/-- A small number is the first word of its slice. -/
theorem limb_word {m : Memory} {d : Word} {len cap v : Nat} (h : Limbs m d len cap v)
    (some : v ≠ 0) (small : v < 2 ^ 64) : len = 1 ∧ readLE m d 8 = BitVec.ofNat 64 v := by
  have ne : len ≠ 0 := fun zero => some (h.zero_iff.mp zero)
  have one : len = 1 := by
    have := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt (h.high ne) small)
    omega
  refine ⟨one, ?_⟩
  have value := h.value
  rw [one, ← readLE_toNat m d (n := 8) le_rfl] at value
  rw [← value, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The mantissa of a number with at most three bytes. -/
theorem raw_small {t : Nat} (few : byteLength t ≤ 3) :
    BitVec.ofNat 64 t <<< (8 * (3 - byteLength t)) = BitVec.ofNat 64 (rawMantissa t) := by
  rw [rawMantissa, ite_eq_left few, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod]

/-- The amount of the shift to the left. -/
theorem left_amount {b : Nat} (few : b ≤ 3) :
    BitVec.toNat ((0#64 - (BitVec.ofNat 64 b + 18446744073709551613#64)) <<< 3 &&& 63#64) =
      8 * (3 - b) := by
  interval_cases b <;> decide

/-- The amount of the shift to the right. -/
theorem right_amount {b : Nat} (many : ¬b ≤ 3) (small : b ≤ 4096) :
    ((BitVec.ofNat 64 b + 18446744073709551613#64) <<< 3).toNat = 8 * (b - 3) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The mantissa of a larger number. -/
theorem raw_large {t : Nat} (many : ¬byteLength t ≤ 3) :
    t / 2 ^ (8 * (byteLength t - 3)) = rawMantissa t := by
  rw [rawMantissa, ite_eq_right many, show 256 = 2 ^ 8 from rfl, ← pow_mul]

/-- The same for the shift of a big integer. -/
theorem raw_shift {z : Int} (pos : 0 ≤ z) (many : ¬byteLength z.toNat ≤ 3) :
    (z / 2 ^ (8 * (byteLength z.toNat - 3))).natAbs = rawMantissa z.toNat := by
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le pos
  rw [← raw_large many, Int.toNat_natCast, show (2 : Int) = (2 : Nat) from rfl, ← Nat.cast_pow,
    ← Int.natCast_ediv, Int.natAbs_natCast]

/-- The mantissa of a number that is not zero is not zero. -/
theorem raw_ne_zero {t : Nat} (some : t ≠ 0) : rawMantissa t ≠ 0 := by
  by_cases few : byteLength t ≤ 3
  · rw [rawMantissa, ite_eq_left few]
    positivity
  · have := le_rawMantissa (not_le.mp few)
    omega

/-- The sign bit of the mantissa. -/
theorem top_bit {w : Nat} (small : w < 2 ^ 24) :
    BitVec.ofNat 64 w &&& 8388608#64 = 0#64 ↔ w < 2 ^ 23 := by
  rw [show 8388608#64 = BitVec.twoPow 64 23 from rfl, BitVec.and_twoPow, BitVec.getLsbD_ofNat,
    Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.reduceLT, decide_true, Bool.true_and, decide_eq_true_eq, ite_eq_right_iff]
  constructor
  · intro h
    by_contra large
    exact absurd (h (by omega)) (by decide)
  · intro low one
    omega

private theorem pack_eq (s : Nat) {w : Nat} (small : w < 2 ^ 24) :
    bitsOf (BitVec.ofNat 64 w ||| BitVec.ofNat 64 s <<< 24) = UInt32.ofNat (s * 2 ^ 24 + w) := by
  apply UInt32.toNat_inj.mp
  rw [bitsOf, UInt32.toNat_ofBitVec, BitVec.setWidth_or, BitVec.or_comm, BitVec.toNat_or,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, UInt32.toNat_ofNat', Nat.shiftLeft_eq]
  have eq : s % 2 ^ 64 * 2 ^ 24 % 2 ^ 64 % 2 ^ 32 = (s % 2 ^ 8) <<< 24 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [eq, Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show w < 2 ^ 32 by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
  omega

/-- The encoding of zero. -/
theorem pack_zero : bitsOf 0#64 = getCompact 0 := by
  have raw : rawMantissa 0 = 0 := by
    rw [rawMantissa, byteLength_zero, ite_eq_left (by decide), Nat.zero_mul]
  rw [getCompact, encodedSize, encodedMantissa, raw, byteLength_zero, Bool.false_and]
  rfl

/-- The encoding of a number whose mantissa has no sign bit. -/
theorem pack_low {t : Nat} (low : rawMantissa t < 2 ^ 23) :
    bitsOf (BitVec.ofNat 64 (rawMantissa t) ||| BitVec.ofNat 64 (byteLength t) <<< 24) =
      getCompact t := by
  rw [pack_eq _ (by omega), getCompact, encodedSize, encodedMantissa,
    ite_eq_right (not_le.mpr low), ite_eq_right (not_le.mpr low), Bool.false_and,
    ite_eq_right Bool.false_ne_true, Nat.add_zero]

/-- The encoding of a number whose mantissa has the sign bit. -/
theorem pack_high {t : Nat} (high : ¬rawMantissa t < 2 ^ 23) :
    bitsOf (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t)) >>> 8) |||
      (BitVec.ofNat 64 (byteLength t) + 1#64) <<< 24) = getCompact t := by
  have small := rawMantissa_lt t
  have half : (BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t)) >>> 8).toNat =
      rawMantissa t / 256 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  have word : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (rawMantissa t)) >>> 8) =
      BitVec.ofNat 64 (rawMantissa t / 256) := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false
      (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, half, BitVec.toNat_ofNat]
  rw [word, ← BitVec.ofNat_add, pack_eq _ (by omega), getCompact, encodedSize, encodedMantissa,
    ite_eq_left (not_lt.mp high), ite_eq_left (not_lt.mp high), Bool.false_and,
    ite_eq_right Bool.false_ne_true]
  exact congrArg UInt32.ofNat (Nat.add_zero _).symm

end BtcLean.Impl.ISA.RV64.Chain
