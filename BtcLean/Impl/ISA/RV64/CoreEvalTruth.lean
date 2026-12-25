import BtcLean.Impl.ISA.RV64.CoreEvalTests
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.BooleanTest

/-!
  # Tests of single bytes on RV64

  OP_VERIFY and OP_IF look for the first byte of an element that is not
  zero. They load it without a sign and compare whole registers.

  Checked claims:
  * The comparisons agree with the comparisons of the bytes.
  * `nextIndex`: the 32-bit index counts the bytes of a short element.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : UInt8} {i n : Nat}

/-- A loaded byte is equal to a constant exactly if the bytes are equal. -/
private theorem byteSame (d : UInt8) :
    (BitVec.zeroExtend 64 c.toBitVec == BitVec.zeroExtend 64 d.toBitVec) = decide (c = d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt8.toBitVec_inj]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at this
    exact BitVec.eq_of_toNat_eq (by omega)
  · rintro h
    rw [h]

/-- The test for a zero byte. -/
theorem byteZero : (BitVec.zeroExtend 64 c.toBitVec == 0#64) = decide (c = 0) :=
  byteSame 0

/-- The test for the sign byte. -/
theorem byteSign : (BitVec.zeroExtend 64 c.toBitVec == 128#64) = decide (c = 0x80) :=
  byteSame 0x80

/-- The next index. -/
theorem nextIndex (small : i < 1000) : BitVec.signExtend 64 (BitVec.truncate 32
    (word i + 1#64)) <<< 32 >>> 32 = word (i + 1) := by
  rw [addSigned (k := 1) (by omega)]
  apply BitVec.eq_of_toNat_eq
  have value := X86.Counts.value (n := i + 1) (by omega)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, value, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by decide)]

end BtcLean.Impl.ISA.RV64.CoreEval
