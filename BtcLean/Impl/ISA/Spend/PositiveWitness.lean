import BtcLean.Impl.ISA.RV64.EngineWitnessAgreement
import BtcLean.Impl.ISA.X86.EngineWitnessPositive
import BtcLean.Impl.ISA.RV64.VerifyWitnessPositive
import BtcLean.Impl.ISA.X86.VerifyWitnessAgreement

/-!
  # One concrete input for all four linked verifiers

  This instance of the positive-constant theorem supplies every
  entry condition. It uses an empty scriptSig, OP_1, no witness and
  all flags off. Each linked client observes the fields it reads
  on this path. The four runtime responders are executable models.

  Checked claims:
  * The first of three inputs and its ordered spent coin give the
    same accepting verdict in scriptCheck and all four linked runs.
  * The statement requires no machine, allocation or trace hypothesis.
-/

namespace BtcLean.Impl.ISA.Spend.PositiveExample

/-- At index zero of the shared transaction, the two btcd binaries
and the two Core binaries return the true verdict of scriptCheck.
Each result retains the concrete machine state, checked return and
modeled runtime transitions of the corresponding linked verifier. -/
theorem agree :
    ∃ verdict : Bool, verdict = Script.scriptCheck flags coins index tx ∧ verdict = true ∧
      RV64.Execute.PositiveRun RV64.EngineWitness.permissions RV64.EngineWitness.live
        RV64.EngineWitness.respond RV64.EngineWitness.memory RV64.EngineWitness.regs
        RV64.EngineWitness.old RV64.EngineWitness.entry.script RV64.EngineWitness.entry.cap
        0x5000 verdict ∧
      X86.Execute.PositiveRun X86.EngineWitness.permissions RV64.EngineWitness.live
        X86.EngineWitness.respond X86.EngineWitness.memory X86.EngineWitness.regs .unknown
        RV64.EngineWitness.old 0 X86.EngineWitness.entry.script X86.EngineWitness.entry.cap
        0x5000 verdict ∧
      RV64.Verify.PositiveRun RV64.VerifyWitness.permissions RV64.VerifyWitness.live
        RV64.VerifyWitness.live RV64.VerifyWitness.respond RV64.VerifyWitness.memory
        RV64.VerifyWitness.regs 0 RV64.VerifyWitness.sp RV64.VerifyWitness.low
        RV64.VerifyWitness.fill 1 verdict ∧
      X86.Verify.PositiveRun X86.VerifyWitness.permissions X86.VerifyWitness.live
        X86.VerifyWitness.live X86.VerifyWitness.respond X86.VerifyWitness.memory
        X86.VerifyWitness.regs .unknown 0 X86.VerifyWitness.sp X86.VerifyWitness.low
        0x6000 0x5000 1 verdict :=
  agree_positive (n := 1) ordered selected spent sig pk (by decide) (by decide) (by decide)
    allowed RV64.EngineWitness.entry X86.EngineWitness.entry RV64.EngineWitness.positiveEntry
    X86.EngineWitness.positiveEntry RV64.VerifyWitness.positiveEntry X86.VerifyWitness.positiveEntry

end BtcLean.Impl.ISA.Spend.PositiveExample
