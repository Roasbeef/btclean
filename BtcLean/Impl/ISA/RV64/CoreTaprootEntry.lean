import BtcLean.Impl.ISA.RV64.CoreProgramStart

/-!
  # A version 1 call of RV64 VerifyWitnessProgram

  Checked claims:
  * Apart from two arguments the call is one for version 0.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State put)
open CoreSpend hiding Linked
open CoreWitness

/-- A call of VerifyWitnessProgram for version 1 outside P2SH, with the
witness at `vec`. -/
structure Entry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (C : ProgramCall) (vec : Word) (mine : List (Word × Nat)) (k : Nat) (u : State) :
    Prop where
  /-- Apart from the version in A1, the call is one for version 0. -/
  call : ProgramEntry p H S base C vec mine k { u with regs := put u.regs 11 0 }
  /-- The second argument is the version. -/
  versionArg : u.regs 11 = 1
  /-- The seventh argument is false. -/
  bareArg : u.regs 16 = 0

end BtcLean.Impl.ISA.RV64.CoreTaproot
