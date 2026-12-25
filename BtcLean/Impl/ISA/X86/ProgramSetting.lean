import BtcLean.Impl.ISA.X86.BytesInput
import BtcLean.Impl.ISA.X86.WitnessProgramCall
import BtcLean.Impl.ISA.X86.WitnessProgramDigestCode
import BtcLean.Impl.ISA.X86.WitnessProgramLeaveCode
import BtcLean.Impl.ISA.X86.WitnessScriptInterpret

/-!
  # The record `ProgramSetting`

  What the caller of VerifyWitnessProgram provides.

  Checked claims: none. The module only states the type for `WitnessProgramExit`.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

/-- What the caller of VerifyWitnessProgram provides. -/
structure ProgramSetting (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (C : ProgramCall) : Prop where
  /-- The storage functions, the stack and the frame. -/
  fixed : FrameFixed p H lib S base fs programShape C.sp C.rest
  /-- The witness functions are mapped. -/
  linked : Linked p base
  /-- So is the interpreter. -/
  interpreter : Interpreter.Linked p base
  /-- The stack guard. -/
  guard : readLE base (fs + 40#64) 8 = C.guard
  /-- The caller is a user program. -/
  user : C.back.toNat < 2 ^ 47
  /-- The status pointer is not null. -/
  errSome : C.err ≠ 0
  /-- The flags are a 32-bit word. -/
  flagsWord : (C.flags.truncate 32).zeroExtend 64 = C.flags
  /-- The flag for minimal pushes is off. -/
  plain : C.flags &&& 64#64 = 0
  /-- The program. It may lie in the frame of the caller. -/
  program : BytesInput p H start (programShape.range C.sp :: C.rest) C.program C.data C.hash

end BtcLean.Impl.ISA.X86.Witness
