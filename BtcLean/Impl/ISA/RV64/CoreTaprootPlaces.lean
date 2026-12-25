import BtcLean.Impl.ISA.Core.SchnorrPlaces
import BtcLean.Impl.ISA.RV64.CoreProgramCall

/-!
  # The objects of the RV64 Schnorr check of the key path

  The key path of VerifyWitnessProgram hands CheckSchnorrSignature objects
  that live in its own frame. `Places` names them.

  Checked claims:
  * None: the module only defines the places.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.ISA.Core (SchnorrPlaces)
open CoreWitness

/-- The objects of the call name the slots of the frame. -/
structure Places (C : ProgramCall) (P : SchnorrPlaces) : Prop where
  /-- The checker. -/
  this : P.this = C.checker
  /-- The key is the program. -/
  key : P.key = C.data
  /-- The execution data is a local variable. -/
  exec : P.exec = C.sp + 552#64
  /-- The status word. -/
  err : P.err = C.err

end BtcLean.Impl.ISA.RV64.CoreTaproot
