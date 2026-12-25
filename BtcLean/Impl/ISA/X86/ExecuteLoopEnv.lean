import BtcLean.Impl.ISA.X86.ExecuteDupLayout
import BtcLean.Impl.ISA.X86.ExecuteEqualCheck
import BtcLean.Impl.ISA.X86.ExecutePushItem

/-!
  # The surroundings of the opcode loop on x86-64

  Every step of the opcode loop has the same premises on the code, the
  tables, the stack and the engine's objects.

  Checked claims:
  * The premises give the access rights of one step and the room of one push.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine

/-- The premises of the opcode loop, apart from the current script. -/
structure LoopEnv (p : Permissions) (live : Word → Prop) (m : Memory)
    (old g vm pair main : Word) : Prop where
  /-- The frame of the constructor and the barrier word. -/
  setup : Setup p live old m
  /-- The wrapper, the loop and Step. -/
  images : Images p live old m
  /-- The parser, the tokenizer and their tables. -/
  parser : ParserImage p live m old g
  /-- The opcode checks and the dispatcher. -/
  code : DispatchImages p live old m
  /-- The jump table of the opcode checks. -/
  targets : Loaded live old m btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets
    (UserSpan p.readable btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets.size)
  /-- The engine and its stack array are new. -/
  held : LoopObjects p live old vm pair main
  /-- The engine lies outside the constructor's stack. -/
  clear : Clear old vm 440
  /-- The live ranges lie outside the constructor's stack. -/
  free : StackClear live old
  /-- The stack array lies outside the frames of the loop. -/
  outside : DisjointRead main (24 * 1003) (child old) 440
  /-- The frame of the opcode handlers. -/
  frame : DupFrame p live old vm main 1003

variable {p : Permissions} {live : Word → Prop} {m : Memory} {old g vm pair main data cap : Word}
  {bytes : List UInt8} {d : Nat}

/-- One step has the access rights that it needs. -/
theorem LoopEnv.access (env : LoopEnv p live m old g vm pair main)
    (ctx : ParseInput p live m old g data cap bytes) : StepAccess p (child old) vm g data bytes :=
  .ofParseInput env.setup env.images env.parser ctx env.held.engine env.free env.clear

/-- The stack array has room for one more item. -/
theorem LoopEnv.space (env : LoopEnv p live m old g vm pair main)
    (ctx : ParseInput p live m old g data cap bytes) (room : d < 1003) :
    PushSpace p (child old) vm main data bytes.length d 1003 :=
  { PushSpace.ofReturned env.held env.setup env.parser ctx env.outside with room := room }

end BtcLean.Impl.ISA.X86.Execute
