import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.InterpreterCode

/-!
  # The parameters of one EvalScript call on x86-64

  Everything that stays the same during a call is collected here: the
  frame, the arguments and the words that the caller expects back.

  The offsets are relative to the stack pointer of the body. Core
  addresses the same slots relative to RBP, which is 1840 bytes higher.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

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

namespace EvalCall

/-- The end of the script. -/
def stop (E : EvalCall) : Word := E.data + word E.code.length

/-- The frame of the function with the stack below it. -/
def range (E : EvalCall) : Word × Nat := (E.sp - BitVec.ofNat 64 65760, 65760 + 1856)

/-- Everything of its caller that the function may change. -/
def ranges (E : EvalCall) : List (Word × Nat) :=
  E.range :: (E.vec, 24) :: (E.err, 4) :: E.blocks

/-- The local variables that do not change after the prologue. The three
pointers at 320 belong to the alternative stack, which stays empty. Only
the script reader changes the cursor at 184. -/
def cells (E : EvalCall) : List (Word × Nat × Word) :=
  [(66#64, 1, 1), (68#64, 4, 0), (72#64, 8, E.checker), (88#64, 8, E.data), (96#64, 4, 0),
    (104#64, 4, E.flags), (112#64, 4, 4294967295#64), (120#64, 8, E.sp + 184#64),
    (128#64, 8, E.sp + 180#64), (136#64, 8, E.sp + 288#64), (144#64, 8, E.stop),
    (152#64, 8, E.err), (160#64, 8, E.vec), (168#64, 4, E.version), (320#64, 8, 0),
    (328#64, 8, 0), (336#64, 8, 0), (1784#64, 8, E.guard), (1800#64, 8, E.g 3),
    (1808#64, 8, E.g 12), (1816#64, 8, E.g 13), (1824#64, 8, E.g 14), (1832#64, 8, E.g 15),
    (1840#64, 8, E.g 5), (1848#64, 8, E.back), (184#64, 8, E.cursor)]

end EvalCall

end BtcLean.Impl.ISA.X86.Interpreter
