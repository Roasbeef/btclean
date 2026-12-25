import BtcLean.Impl.ISA.X86.InterpreterJump
import BtcLean.Script.Interpreter.ConditionStack

/-!
  # The open conditionals as Core stores them

  Bitcoin Core keeps the open conditionals as their number and the position
  of the first false one. The value `0xffffffff` stands for no false
  conditional.

  Checked claims:
  * The position of a false conditional is never the value for none.
  * The registers hold small counts without a change.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ConditionStack)

set_option maxRecDepth 65536

variable {out : Word} {count n : Nat}

/-- The position of the first false conditional as Core stores it. -/
def closedWord (c : ConditionStack) : Word := (c.firstFalse.map word).getD 4294967295#64

/-- The size of a list of headers gives their number. -/
theorem headerCount (small : count ≤ 2048) :
    (out + (word (24 * count) + -out)).sshiftRight 3 * 12297829382473034411#64 = word count := by
  have := RV64.Eval.count out (n := count) (by omega)
  refine Eq.trans ?_ this
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The position of a false conditional is not the value for none. -/
theorem closed_ne_none (small : n < 4294967295) : (word n == 4294967295#64) = false := by
  apply beq_false_of_ne
  intro same
  have := congrArg BitVec.toNat same
  rw [Counts.value (by omega)] at this
  change n = 4294967295 at this
  omega

/-- One less than a count. -/
theorem count_pred (small : n < 2 ^ 31) : BitVec.zeroExtend 64 (BitVec.truncate 32
    (word (n + 1) + 18446744073709551615#64)) = word n := by
  rw [show word (n + 1) = word n + 1#64 from (Counts.add n 1).symm, BitVec.add_assoc]
  exact (congrArg _ (congrArg _ (BitVec.add_zero _))).trans (Counts.low (by omega))

/-- The value for no false conditional in a register. -/
theorem noneLow : BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64) =
    4294967295#64 := by decide

theorem noneSame : BitVec.zeroExtend 64 (BitVec.truncate 32 4294967295#64) =
    4294967295#64 := by decide

/-- A positive count is not zero. -/
theorem count_succ_ne (small : n < 2 ^ 31) : (word (n + 1) == 0#64) = false := by
  rw [show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
  simp

end BtcLean.Impl.ISA.X86.Interpreter
