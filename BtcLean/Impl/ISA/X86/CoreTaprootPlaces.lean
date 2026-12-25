import BtcLean.Impl.ISA.X86.CheckSchnorrMain
import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The objects of the Schnorr check inside x86-64 VerifyWitnessProgram

  Checked claims:
  * The checker, the key, the execution data and the status word of the check
    are those of VerifyWitnessProgram.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.ISA.Core (SchnorrPlaces)
open Witness

/-- The objects of the call name the slots of the frame. -/
structure Places (C : ProgramCall) (P : SchnorrPlaces) : Prop where
  /-- The checker. -/
  this : P.this = C.checker
  /-- The key is the program. -/
  key : P.key = C.data
  /-- The execution data is a local variable. -/
  exec : P.exec = C.sp + 528#64
  /-- The status word. -/
  err : P.err = C.err

end BtcLean.Impl.ISA.X86.CoreTaproot
