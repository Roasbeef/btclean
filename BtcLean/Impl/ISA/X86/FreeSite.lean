import BtcLean.Impl.ISA.X86.FrameRelease
import BtcLean.Impl.ISA.X86.WitnessScriptInterpret
import BtcLean.Impl.ISA.X86.WitnessScriptLeaveCode

/-!
  # The record `FreeSite`

  The registers during the release.

  Checked claims: none. The module only states the type for `WitnessScriptRelease`.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (lowByte_eq lowByte_move)
open StackBlock (spots)

/-- The registers during the release. -/
structure FreeSite (C : ExecuteCall) (fs out stop value pc : Word) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The thread base. -/
  tls : v.fsBase = fs
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false
  /-- The stack pointer. -/
  top : v.regs 4 = C.sp
  /-- The frame pointer. -/
  frame : v.regs 5 = C.sp + 144#64
  /-- The end of the elements. -/
  stop : v.regs 12 = stop
  /-- The start of the elements. -/
  first : v.regs 14 = out
  /-- The result is one byte. -/
  value : (v.regs 15).truncate 8 = value.truncate 8

end BtcLean.Impl.ISA.X86.Witness
