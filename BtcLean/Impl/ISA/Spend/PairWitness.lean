import BtcLean.Impl.ISA.Spend.PairAgreement
import BtcLean.Impl.ISA.RV64.EngineWitnessPush
import BtcLean.Impl.ISA.X86.EngineWitnessPush
import BtcLean.Impl.ISA.RV64.VerifyPairExample
import BtcLean.Impl.ISA.X86.VerifyPairExample

/-!
  # A two-push spend with four concrete machine entries

  The selected input has an empty scriptSig. Its coin pays to
  01 00 4c 01 01, which leaves a true item above a false one.
  Supply all four entry states and all runtime responses to
  the general agreement theorem for this script shape.

  Checked claims:
  * Both btcd engines and both Core verifiers return true for
    this input, as does the independent Script evaluator.
-/

namespace BtcLean.Impl.ISA.Spend.PushExample

open PositiveExample

/-- All four linked runs accept input zero with the same scriptCheck
verdict. Each entry and runtime is instantiated in the proof. -/
theorem agree_four :
    ∃ verdict : Bool, verdict = Script.scriptCheck flags coins index tx ∧ verdict = true ∧
      RV64.Execute.PushSequenceRun RV64.EngineWitness.permissions RV64.EngineWitness.live
        RV64.EngineWitness.respond RV64.EngineWitness.Push.memory RV64.EngineWitness.Push.regs
        RV64.EngineWitness.old RV64.EngineWitness.Push.entry.script
        RV64.EngineWitness.Push.entry.cap
        0x5000 2 verdict ∧
      X86.Execute.PushSequenceRun X86.EngineWitness.permissions RV64.EngineWitness.live
        X86.EngineWitness.respond X86.EngineWitness.Push.memory X86.EngineWitness.Push.regs .unknown
        RV64.EngineWitness.old 0 X86.EngineWitness.Push.entry.script
        X86.EngineWitness.Push.entry.cap
        0x5000 2 verdict ∧
      RV64.Verify.PairRun RV64.VerifyPairExample.permissions RV64.VerifyPairExample.live
        RV64.VerifyPairExample.live RV64.VerifyPairExample.respond RV64.VerifyPairExample.memory
        RV64.VerifyPairExample.regs 0 RV64.VerifyWitness.sp RV64.VerifyWitness.low
        RV64.VerifyWitness.fill 0x5300 [0] [1] verdict ∧
      X86.Verify.PairRun X86.VerifyPairExample.permissions X86.VerifyPairExample.live
        X86.VerifyPairExample.live X86.VerifyPairExample.respond X86.VerifyPairExample.memory
        X86.VerifyWitness.regs .unknown 0 X86.VerifyWitness.sp X86.VerifyWitness.low
        0x6000 0x5000 0x5300 [0] [1] verdict := by
  obtain ⟨verdict, check, _, runs, rv, x86⟩ :=
    agree_pair (flags := flags) ordered selected.1 selected.2.2 selected.2.1 pk
      RV64.VerifyPairExample.decoded.1 (by decide) (by decide)
      RV64.VerifyPairExample.decoded.2 (by decide) (by decide)
      RV64.EngineWitness.Push.entry X86.EngineWitness.Push.entry
      RV64.EngineWitness.Push.machine X86.EngineWitness.Push.machine
      RV64.VerifyPairExample.entry X86.VerifyPairExample.entry
  exact ⟨verdict, check, check.trans accepted, runs.1, runs.2, rv, x86⟩

end BtcLean.Impl.ISA.Spend.PushExample
