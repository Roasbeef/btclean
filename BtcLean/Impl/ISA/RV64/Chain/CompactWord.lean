import BtcLean.Consensus.Pow.Compact
import BtcLean.Impl.ISA.RV64.Block

/-!
  # The machine words of a compact target

  The compiler works on 64-bit registers and extends 32-bit results by
  shifts. These lemmas give the values of the words that CompactToBig computes.

  Checked claims:
  * `exponent_eq`, `mantissa_eq`, `word_eq` and `bit_eq`: the words are the
    exponent, the mantissa, the shifted mantissa and the sign bit of the
    encoding.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Consensus.Pow (compactSize compactWord)

/-- The compact target in the low half of a register. -/
def bitsOf (x : Word) : UInt32 := UInt32.ofBitVec (x.setWidth 32)

/-- A zero-extended target. -/
theorem bitsOf_ofNat (bits : UInt32) : bitsOf (BitVec.ofNat 64 bits.toNat) = bits := by
  apply UInt32.toNat_inj.mp
  rw [bitsOf, UInt32.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := bits.toNat_lt
  omega

private theorem extended (y : BitVec 32) (low : y.toNat < 2 ^ 31) :
    BitVec.signExtend 64 y <<< 32 >>> 32 = BitVec.ofNat 64 y.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false
    (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The mantissa. -/
theorem mantissa_eq (x : Word) :
    x &&& 8388607#64 = BitVec.ofNat 64 ((bitsOf x).toNat % 2 ^ 23) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (8388607#64).toNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, bitsOf, UInt32.toNat_ofBitVec,
    BitVec.toNat_setWidth]
  omega

/-- The exponent. -/
theorem exponent_eq (x : Word) : BitVec.signExtend 64 (BitVec.setWidth 32 x >>> 24) <<< 32 >>> 32 =
    BitVec.ofNat 64 (compactSize (bitsOf x)) := by
  have eq : (BitVec.setWidth 32 x >>> 24).toNat = compactSize (bitsOf x) := by
    rw [BitVec.toNat_ushiftRight, compactSize, bitsOf, UInt32.toNat_ofBitVec,
      Nat.shiftRight_eq_div_pow]
  have := (BitVec.setWidth 32 x).isLt
  rw [extended _ (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega), eq]

/-- The mantissa that is shifted right for a small exponent. -/
theorem word_eq {bits : UInt32} (small : compactSize bits ≤ 3) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (bits.toNat % 2 ^ 23)) >>>
      BitVec.toNat ((0#64 - (BitVec.ofNat 64 (compactSize bits) + 18446744073709551613#64)) <<< 3
        &&& 31#64)) <<< 32 >>> 32 = BitVec.ofNat 64 (compactWord bits) := by
  have low : bits.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  rw [compactWord, ite_eq_left small]
  generalize bits.toNat % 2 ^ 23 = v at low ⊢
  generalize compactSize bits = e at small ⊢
  have amount : BitVec.toNat ((0#64 - (BitVec.ofNat 64 e + 18446744073709551613#64)) <<< 3 &&&
      31#64) = 8 * (3 - e) := by
    interval_cases e <;> decide
  have half : (BitVec.setWidth 32 (BitVec.ofNat 64 v)).toNat = v := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have eq : (BitVec.setWidth 32 (BitVec.ofNat 64 v) >>> (8 * (3 - e))).toNat =
      v / 256 ^ (3 - e) := by
    rw [BitVec.toNat_ushiftRight, half, Nat.shiftRight_eq_div_pow,
      show 2 ^ (8 * (3 - e)) = 256 ^ (3 - e) from pow_mul 2 8 _]
  rw [amount, extended _ (by rw [eq]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), eq]

/-- The sign bit. -/
theorem bit_eq (x : Word) : BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& 8388608#64 = 0#64 ↔
    ¬(bitsOf x).toNat / 2 ^ 23 % 2 = 1 := by
  rw [bitsOf, UInt32.toNat_ofBitVec, show 8388608#64 = BitVec.twoPow 64 23 from rfl,
    BitVec.and_twoPow, BitVec.getLsbD_setWidth, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.reduceLT, decide_true, Bool.true_and, decide_eq_true_eq, ite_eq_right_iff]
  exact ⟨fun h bit => absurd (h bit) (by decide), fun h bit => absurd bit h⟩

end BtcLean.Impl.ISA.RV64.Chain
