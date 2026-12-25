import BtcLean.Impl.ISA.X86.ProgramSetting

/-!
  # The record `ProgramSite`

  The registers of the body.

  Checked claims: none. The module only states the type for `WitnessProgramExit`.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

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
