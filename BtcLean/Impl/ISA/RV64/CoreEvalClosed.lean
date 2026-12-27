import BtcLean.Impl.ISA.RV64.CoreEvalBetween
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Script.Interpreter.ConditionStack

/-!
  # The open conditionals as Core stores them on RV64

  Bitcoin Core keeps the open conditionals as their number and the position
  of the first false one. On RV64 the position is in X24, and minus one
  stands for no false conditional.

  Checked claims:
  * The position of a false conditional is never the value for none.
  * `EvalCall.closed_test`: the value for none says that the current branch
    runs.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ConditionStack ExecState)

variable {E : EvalCall} {s : ExecState} {L : Layout} {n : Nat}

/-- The position of the first false conditional as Core stores it. -/
def closedWord (c : ConditionStack) : Word :=
  (c.firstFalse.map word).getD 18446744073709551615#64

/-- The position of a false conditional is not the value for none. -/
theorem closed_ne_none (small : n < 2 ^ 63) : (word n == 18446744073709551615#64) = false := by
  apply beq_false_of_ne
  intro same
  have := congrArg BitVec.toNat same
  rw [X86.Counts.value (by omega)] at this
  change n = 18446744073709551615 at this
  omega

/-- The variable for the first false conditional says if the branch runs. -/
theorem closedWord_test {bits : List Bool} (few : bits.length ≤ 4000000) :
    (closedWord (.ofList bits) == 18446744073709551615#64) = bits.all id := by
  have test := ConditionStack.allTrue_ofList bits
  rw [ConditionStack.allTrue] at test
  rw [← test, closedWord]
  cases first : (ConditionStack.ofList bits).firstFalse with
  | none => decide
  | some i =>
    have lt := (List.findIdx?_eq_some_iff_findIdx_eq.mp first).1
    rw [List.length_reverse] at lt
    exact closed_ne_none (by omega)

/-- The same for the variable of the call. -/
theorem EvalCall.closed_test (few : s.conditions.length ≤ 4000000) :
    ((E.during s L).closed == 18446744073709551615#64) = s.conditions.all id :=
  closedWord_test few

/-- A new conditional is the first false one if all others are true and it is
false. -/
theorem closedWord_cons {bit : Bool} {bits : List Bool} : closedWord (.ofList (bit :: bits)) =
    if bits.all id && !bit then word bits.length else closedWord (.ofList bits) := by
  rw [ConditionStack.ofList_cons, ← ConditionStack.allTrue_ofList bits, closedWord,
    ConditionStack.pushBack, ConditionStack.allTrue]
  dsimp only
  split <;> rfl

end BtcLean.Impl.ISA.RV64.CoreEval
