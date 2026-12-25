import BtcLean.Impl.ISA.X86.BuildWitnessRedeemAccess

/-!
  # The code of btcd's search for a witness program on x86-64

  buildWitnessProgram and the function that it calls most often, IsWitnessProgram.

  Checked claim:
  * The code survives the writes of the search in a P2SH input.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {sp : Word}

/-- The machine code of the helper and of IsWitnessProgram. -/
structure Methods (p : Permissions) (m : Memory) : Prop where
  /-- The helper is loaded. -/
  build : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m
  /-- It is executable. -/
  method : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size
  /-- IsWitnessProgram is loaded. -/
  check : Mapped btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram m
  /-- It is executable. -/
  test : UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size

/-- The code survives writes to the stack area. -/
theorem Methods.after (h : Methods p m) (write : UserSpan p.writable (lowest sp) 457)
    (framed : Framed m out (lowest sp) 457) : Methods p out :=
  ⟨framed.mapped (FinalData.textAway write h.method) h.build, h.method,
    framed.mapped (FinalData.textAway write h.test) h.check, h.test⟩

end BtcLean.Impl.ISA.X86.BuildWitness
