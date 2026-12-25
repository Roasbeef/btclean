import BtcLean.Impl.ISA.X86.WitnessProgramCall

/-!
  # The registers of VerifyWitnessProgram on x86-64

  Some registers have the same value in the whole body of the function.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The registers of the body. -/
structure ProgramSite (C : ProgramCall) (fs pc : Word) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The thread base. -/
  tls : v.fsBase = fs
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false
  /-- The stack pointer. -/
  top : v.regs 4 = C.sp
  /-- The frame pointer. -/
  frame : v.regs 5 = C.sp + 720#64

end BtcLean.Impl.ISA.X86.Witness
