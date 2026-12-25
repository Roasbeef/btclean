import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.LoopDispatch
/-!
  # The code of btcd's x86-64 executeOpcode

  The method tests for a disabled opcode with a jump table of 28 entries.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages

/-- The code of executeOpcode and its jump table are inputs, and so is the code
of the dispatcher. -/
structure Executes (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- The code. -/
  code : Linked p I m (btcdAMD64ExecuteOpcodeBase, btcdAMD64ExecuteOpcode)
  /-- The jump table can be read. -/
  read : Span p.readable btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets.size
  /-- The jump table is an input. -/
  fixed : Span I btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets.size
  /-- Its entries. -/
  targets : Mapped btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets m
  /-- The code of the dispatcher and the opcode table. -/
  dispatch : Dispatches p I m

end BtcLean.Impl.ISA.X86.Loop
