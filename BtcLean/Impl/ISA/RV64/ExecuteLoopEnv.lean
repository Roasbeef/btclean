import BtcLean.Impl.ISA.RV64.ExecuteObjects
import BtcLean.Impl.ISA.RV64.ExecutePushPath
import BtcLean.Impl.ISA.RV64.ExecuteZeroFrame

/-!
  # The surroundings of the opcode loop on RV64

  Every step of the opcode loop has the same premises on the code, the
  tables, the stack and the engine's objects. This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine

/-- The premises of the opcode loop, apart from the current script. -/
structure LoopEnv (p : Permissions) (live : Word → Prop) (m : Memory)
    (old g vm pair main : Word) : Prop where
  /-- The constructor and the barrier word. -/
  setup : Setup p live old m
  /-- The wrapper, the loop and Step. -/
  images : Images p live old m
  /-- The parser, the tokenizer and their tables. -/
  parser : ParserImage p live m old g
  /-- executeOpcode. -/
  code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
  /-- The dispatcher. -/
  dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
  /-- The opcode records can be read. -/
  table : Span p.readable btcdRV64OpcodesBase (256 * 32)
  /-- The engine and its stack array are new. -/
  held : LoopObjects p live old vm pair main
  /-- The engine lies outside the constructor's stack. -/
  clear : Clear old vm 440
  /-- The script list lies outside the constructor's stack. -/
  clearPair : Clear old pair 48
  /-- The live ranges lie outside the constructor's stack. -/
  free : StackClear live old
  /-- The dispatcher's frame. -/
  frame : DispatchStack p live old vm main
  /-- The stack array lies outside all frames of the loop. -/
  array : DisjointRead (dispatchBase old) 472 main (24 * 1003)
  /-- The script list lies outside the dispatcher's frame. -/
  away : DisjointRead (dispatchBase old) 136 pair 48

end BtcLean.Impl.ISA.RV64.Execute
