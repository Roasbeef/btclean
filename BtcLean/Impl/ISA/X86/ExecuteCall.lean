import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.WitnessScriptEnter

/-!
  # The record `ExecuteCall`

  The parameters of one call of ExecuteWitnessScript.

  Checked claims:
  * The shape has room for storage calls.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

/-- The parameters of one call of ExecuteWitnessScript. -/
structure ExecuteCall where
  /-- The stack pointer of the body. -/
  sp : Word
  /-- The caller's registers. -/
  g : Nat → Word
  /-- The return address. -/
  back : Word
  /-- The stack guard. -/
  guard : Word
  /-- The script object. -/
  script : Word
  /-- The script bytes. -/
  data : Word
  /-- The contents of the script. -/
  code : List UInt8
  /-- The verification flags. -/
  flags : Word
  /-- The signature version: 1 for version 0 witness scripts and 3 for tapscripts. -/
  version : Word
  /-- The signature checker. -/
  checker : Word
  /-- The execution data. -/
  exec : Word
  /-- The bytes of the execution data that the call may change. EvalScript
  changes 40 of them, and 121 in a tapscript, where it charges the budget. -/
  execSize : Nat
  /-- The status word. -/
  err : Word

/-- The stack that a call uses. EvalScript and its callees need most of it. -/
def executeShape : FrameShape := ⟨67632, 176⟩

/-- The shape has room for storage calls. -/
theorem executeShape_usable : executeShape.Usable := ⟨by decide, by decide⟩

/-- The local variables that never change. -/
def ExecuteCall.cells (C : ExecuteCall) : List (Word × Nat × Word) :=
  [(0#64, 8, C.exec), (8#64, 8, C.checker), (24#64, 8, C.err), (32#64, 4, C.flags),
    (36#64, 4, C.version), (88#64, 8, C.guard), (104#64, 8, C.g 3), (112#64, 8, C.g 12),
    (120#64, 8, C.g 13), (128#64, 8, C.g 14), (136#64, 8, C.g 15), (144#64, 8, C.g 5),
    (152#64, 8, C.back)]

/-- What the function may change for its caller: the status and the
execution data. -/
def ExecuteCall.rest (C : ExecuteCall) : List (Word × Nat) :=
  [(C.err, 4), (C.exec, C.execSize)]

end BtcLean.Impl.ISA.X86.Witness
