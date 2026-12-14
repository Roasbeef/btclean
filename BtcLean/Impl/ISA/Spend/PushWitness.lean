import BtcLean.Impl.ISA.Spend.PushSequenceBtcd
import BtcLean.Impl.ISA.RV64.EngineWitnessPush
import BtcLean.Impl.ISA.X86.EngineWitnessPush

/-!
  # A closed two-push spend on both linked btcd binaries

  The two entries use the same input, coin and five locking bytes.
  Each uses its own linked instructions, permissions and deterministic
  responses to allocator and error-conversion calls.

  Checked claims:
  * The two linked constructors and Execute calls give the true
    verdict of scriptCheck for this concrete input.
-/

namespace BtcLean.Impl.ISA.Spend.PushExample

open PositiveExample

/-- Input zero spends the coin whose final push puts one above zero.
The two checked btcd executions agree with scriptCheck and accept. -/
theorem agree :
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
        0x5000 2 verdict := by
  obtain ⟨verdict, check, _, _, run⟩ :=
    agree_btcdPushSequence (flags := flags) ordered selected.1 selected.2.2 selected.2.1 pk seq
      (by decide) (by decide) (by decide) (by decide)
      RV64.EngineWitness.Push.entry X86.EngineWitness.Push.entry
      RV64.EngineWitness.Push.machine X86.EngineWitness.Push.machine
  exact ⟨verdict, check, check.trans accepted, run⟩

end BtcLean.Impl.ISA.Spend.PushExample
