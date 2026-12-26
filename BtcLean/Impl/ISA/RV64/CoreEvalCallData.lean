import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreEvalCode
import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Script.Interpreter.ConditionStack

/-!
  # The parameters of one EvalScript call on RV64

  Everything that a handler can rely on is collected here: the frame, the
  arguments and the words that the caller expects back. The fields from
  `cursor` on are local variables of the loop. Between two steps they get
  new values. Before the first step they have the values given as defaults.

  Offsets are relative to the stack pointer of the body.

  Two sizes depend on the signature version. A tapscript also changes the
  signature budget and a stored hash in the execution data. Its length has
  no limit of its own. This model bounds it by 4000000 bytes, which is its
  largest vector of bytes.

  Checked claims:
  * `EvalCall.closed_eq`: the variable for the first false conditional has
    the value for none if all open conditionals are true.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ConditionStack)

/-- The parameters of one call of EvalScript. -/
structure EvalCall where
  /-- The stack pointer of the body. -/
  sp : Word
  /-- The caller's registers. -/
  g : Nat → Word
  /-- The return address. -/
  back : Word
  /-- The stack guard. -/
  guard : Word
  /-- The script stack. -/
  vec : Word
  /-- The blocks of the script stack before the call. -/
  blocks : List (Word × Nat)
  /-- The script object. -/
  script : Word
  /-- The script bytes. -/
  data : Word
  /-- The contents of the script. -/
  code : List UInt8
  /-- The verification flags. -/
  flags : Word
  /-- The signature checker. -/
  checker : Word
  /-- The signature version. -/
  version : Word
  /-- The status word. -/
  err : Word
  /-- The position of the script reader. -/
  cursor : Word
  /-- The execution data. -/
  exec : Word := 0
  /-- The index of the current opcode. -/
  position : Nat := 0
  /-- The open conditionals in Core's encoding. -/
  conditions : ConditionStack := .initial
  /-- The position in the script after the last OP_CODESEPARATOR. Signatures
  commit to the code from there on. -/
  separator : Nat := 0
  /-- The first header of the alternative stack. -/
  altFirst : Word := 0
  /-- The end of the headers of the alternative stack. -/
  altLast : Word := 0
  /-- The end of the space for headers of the alternative stack. -/
  altStop : Word := 0
  /-- The hash of the output that SINGLE signs, if there is such an output.
  The signature check of a tapscript may store it in the execution data. -/
  single : Option (List UInt8) := none

namespace EvalCall

/-- The end of the script. -/
def stop (E : EvalCall) : Word := E.data + word E.code.length

/-- The code that signatures commit to. -/
def scriptCode (E : EvalCall) : List UInt8 := E.code.drop E.separator

/-- Its start. -/
def codeStart (E : EvalCall) : Word := E.data + word E.separator

/-- The number of open conditionals. -/
def depth (E : EvalCall) : Word := word E.conditions.size

/-- The index of the first conditional with a false condition, or `-1` if
the current branch is executed. -/
def closed (E : EvalCall) : Word :=
  (E.conditions.firstFalse.map word).getD 18446744073709551615#64

/-- The size of the execution data that the function may change. For a
tapscript this includes the signature budget and the stored hash of the
signed output. -/
def execSize (E : EvalCall) : Nat := if E.version = 3#64 then 121 else 40

/-- The longest script that is run. -/
def limit (E : EvalCall) : Nat := if E.version = 3#64 then 4000000 else 10000

/-- The frame of the function with the stack below it. -/
def range (E : EvalCall) : Word × Nat := (E.sp - BitVec.ofNat 64 65776, 65776 + 1744)

/-- Everything of its caller that the function may change. -/
def ranges (E : EvalCall) : List (Word × Nat) :=
  E.range :: (E.vec, 24) :: (E.err, 4) :: E.blocks

/-- The local variables that no handler changes by itself. The three
pointers at 336 belong to the alternative stack. Only the script reader
changes the cursor at 208. The slots at 104 and 112 hold the policy flag for
minimal pushes. -/
def cells (E : EvalCall) : List (Word × Nat × Word) :=
  [(24#64, 8, E.sp + 312#64), (32#64, 8, E.sp + 204#64), (40#64, 8, E.sp + 208#64),
    (48#64, 8, E.codeStart), (56#64, 8, E.flags), (64#64, 8, 18446744073449405968#64),
    (80#64, 8, E.exec), (88#64, 8, E.checker), (96#64, 8, E.depth), (104#64, 8, 0),
    (112#64, 8, 0), (188#64, 4, E.version), (208#64, 8, E.cursor), (336#64, 8, E.altFirst),
    (344#64, 8, E.altLast), (352#64, 8, E.altStop), (1624#64, 8, E.guard), (1640#64, 8, E.g 27),
    (1648#64, 8, E.g 26), (1656#64, 8, E.g 25), (1664#64, 8, E.g 24), (1672#64, 8, E.g 23),
    (1680#64, 8, E.g 22), (1688#64, 8, E.g 21), (1696#64, 8, E.g 20), (1704#64, 8, E.g 19),
    (1712#64, 8, E.g 18), (1720#64, 8, E.g 9), (1728#64, 8, E.g 8), (1736#64, 8, E.back)]

/-- The registers that hold local variables of the loop. -/
def live (E : EvalCall) : List (Nat × Word) :=
  [(2, E.sp), (3, E.g 3), (4, E.g 4), (9, E.vec), (18, E.script), (19, E.err), (21, E.version),
    (22, E.version), (23, word E.position), (24, E.closed), (27, E.stop)]

/-- Every version may change the first 40 bytes. -/
theorem execSize_ge (E : EvalCall) : 40 ≤ E.execSize := by
  unfold execSize
  split <;> decide

/-- No version changes more than 121 bytes. -/
theorem execSize_le (E : EvalCall) : E.execSize ≤ 121 := by
  unfold execSize
  split <;> decide

/-- Every version runs scripts of 10000 bytes. -/
theorem limit_ge (E : EvalCall) : 10000 ≤ E.limit := by
  unfold limit
  split <;> decide

/-- Every script fits in the largest vector of bytes. -/
theorem limit_le (E : EvalCall) : E.limit ≤ 4000000 := by
  unfold limit
  split <;> decide

/-- Before tapscript the limit is 10000 bytes. -/
theorem limit_old {E : EvalCall} (old : E.version ≠ 3#64) : E.limit = 10000 :=
  ite_eq_right_iff.mpr fun is => absurd is old

/-- All open conditionals have a true condition. -/
theorem closed_eq {E : EvalCall} (run : E.conditions.allTrue = true) :
    E.closed = 18446744073709551615#64 := by
  rw [ConditionStack.allTrue, Option.isNone_iff_eq_none] at run
  rw [closed, run]
  rfl

end EvalCall

end BtcLean.Impl.ISA.RV64.CoreEval
