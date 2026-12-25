import BtcLean.Impl.ISA.Direct
import BtcLean.Script.Num

/-!
  # Script numbers in a machine word

  btcd reads a stack item as a number. It collects the bytes in a word from
  the lowest to the highest. Then it clears the sign bit and negates.

  Checked claims:
  * One more byte extends the little-endian value.
  * The final word is the decoded Script number for up to four bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

/-- The low byte of a number shifts to its place. -/
theorem append_byte (low : List UInt8) (b : UInt8) (few : low.length < 4) :
    word (littleEndianValue low) ||| (b.toBitVec.zeroExtend 64) <<< (8 * low.length) =
      word (littleEndianValue (low ++ [b])) := by
  have small := littleEndianValue_lt low
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul] at small
  have byte := b.toNat_lt
  have wide : 2 ^ (8 * low.length) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [littleEndianValue_append, show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul]
  have value : ((b.toBitVec.zeroExtend 64) <<< (8 * low.length)).toNat =
      b.toNat <<< (8 * low.length) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    rw [Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt]
    nlinarith
  rw [BitVec.toNat_or, value, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt small,
    Nat.shiftLeft_eq]
  simp only [littleEndianValue]
  rw [Nat.mod_eq_of_lt (by nlinarith)]
  ring

/-- The last byte has the sign in its high bit. Taking it off and negating gives
the Script number of the bytes. -/
theorem sign_byte (low : List UInt8) (b : UInt8) (few : low.length < 4) :
    (if (b.toBitVec.zeroExtend 64 :
    Word) &&& 128 = 0 then word (littleEndianValue (low ++ [b])) else
      -(word (littleEndianValue (low ++ [b])) &&& ~~~((128 : Word) <<< (8 * low.length)))) =
      BitVec.ofInt 64 (decode (low ++ [b])) := by
  rw [decode_append_singleton]
  have high : (b.toBitVec.zeroExtend 64 : Word) &&& 128 = 0 ↔ ¬128 ≤ b.toNat := by
    have : (128 ≤ b.toNat) ↔ (128 : BitVec 8) ≤ b.toBitVec := Iff.rfl
    rw [this]
    generalize b.toBitVec = x
    constructor <;> intro h <;> bv_decide
  have byte := b.toNat_lt
  have small := littleEndianValue_lt low
  have sum : littleEndianValue (low ++ [b]) =
      littleEndianValue low + 256 ^ low.length * b.toNat := by
    rw [littleEndianValue_append]
    simp [littleEndianValue]
  by_cases neg : 128 ≤ b.toNat
  · rw [ite_eq_right (fun h => high.mp h neg), ite_eq_left neg, BitVec.ofInt_neg,
    BitVec.ofInt_natCast]
    congr 1
    have split : littleEndianValue (low ++ [b]) = 2 ^ (8 * low.length + 7) * 1 +
        (littleEndianValue low + 256 ^ low.length * (b.toNat % 128)) := by
      rw [sum, show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul, pow_add]
      calc _ = littleEndianValue low + 2 ^ (8 * low.length) * (128 + b.toNat % 128) := by
            rw [show 128 + b.toNat % 128 = b.toNat by omega]
        _ = _ := by ring
    have less : littleEndianValue low + 256 ^ low.length * (b.toNat % 128) <
        2 ^ (8 * low.length + 7) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul] at small ⊢
      have : b.toNat % 128 ≤ 127 := by omega
      rw [pow_add]
      nlinarith
    rw [split]
    generalize littleEndianValue low + 256 ^ low.length * (b.toNat % 128) = value at less
    rw [Nat.two_pow_add_eq_or_of_lt less]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have mask : (128 : Word) <<< (8 * low.length) = BitVec.twoPow 64 (8 * low.length + 7) := by
      generalize low.length = n at few
      interval_cases n <;> decide
    rw [mask, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_twoPow, word,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.mul_one,
      Nat.testBit_two_pow]
    by_cases place : 8 * low.length + 7 = i
    · subst place
      simp [Nat.testBit_lt_two_pow less]
    · simp [place, hi]
  · rw [ite_eq_left (high.mpr neg), ite_eq_right neg, BitVec.ofInt_natCast, sum,
      Nat.mod_eq_of_lt (show b.toNat < 128 by omega)]

end BtcLean.Impl.ISA.Spend
