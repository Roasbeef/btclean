import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Script.Bool

/-!
  # Facts for the test of a stack element as a Boolean on x86-64

  Bitcoin Core has one source function for this test, and the compiler has
  put a copy into every user. Each copy looks for the first byte that is not
  zero and then compares it with the sign byte.

  Checked claims:
  * The machine tests agree with the cases of the reference `castToBool`.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (castToBool)

variable {i : Nat}

/-- The test of a zero byte. -/
theorem zeroByte : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (BitVec.truncate 8 (BitVec.zeroExtend 64 0#8)))) == 0#64) = true := by decide

/-- The test of another byte. -/
theorem someByte {x : BitVec 8} (some : x ≠ 0#8) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 x)))) == 0#64) = false := by
  bv_decide

/-- The end of a byte string that starts with a nonzero byte is found by
its length. -/
theorem lastByte {n : Nat} (lt : i < n) (small : n ≤ 520) :
    (word n + 18446744073709551615#64 == word i) = decide (n = i + 1) := by
  have value := Counts.value (n := n) (by omega)
  have value' := Counts.value (n := i) (by omega)
  by_cases last : n = i + 1
  · simp only [last, decide_true, beq_iff_eq]
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  · simp only [last, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add, value, value', BitVec.toNat_ofNat] at this
    omega

/-- A nonzero byte is false only as a final sign byte. -/
theorem castToBool_some {c : UInt8} {rest : List UInt8} (some : c ≠ 0) :
    castToBool (c :: rest) = !(decide (rest = []) && decide (c = 0x80)) := by
  simp only [castToBool, beq_iff_eq, some, ↓reduceIte]
  cases rest <;> simp

/-- The comparison with the sign byte. -/
theorem signByte (c : UInt8) : (BitVec.zeroExtend 64 c.toBitVec <<< 56 ==
    BitVec.zeroExtend 64 128#8 <<< 56) = decide (c = 0x80) := by
  rw [show (decide (c = 0x80)) = decide (c.toBitVec = 128#8) from
    decide_eq_decide.mpr UInt8.toBitVec_inj.symm]
  generalize c.toBitVec = x
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    bv_decide
  · rintro rfl
    rfl

end BtcLean.Impl.ISA.X86
