import BtcLean.Impl.ISA.X86.EngineWitnessPushSetup
import BtcLean.Impl.ISA.X86.EngineWitnessZeroRun
import BtcLean.Impl.ISA.X86.ExecutePushSpend

/-!
  # The AMD64 btcd constructor and Execute on two pushes

  A direct push of zero leaves the first stack item false.
  PUSHDATA1 then puts a true byte into slot one. The responder
  protects the second header across the ignored DropN error.

  Checked claims:
  * The caller supplies every premise of the push sequence entry.
  * The checked constructor and Execute path accepts the same
    input and spent coin as the independent script check.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Push

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (old live Segment separate prior priorSpan window)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The checked conversion protects the top slot at index one. The
responder supplies all reached requests on any returned engine. -/
theorem calls :
    ∀ vm pair main alt s, Returned permissions live respond old 0 vm pair main alt regs
      .unknown memory entry.script 0 entry.cap s →
      DisjointRead main (24 * 1003) (child old) 440 ∧
      PushSequenceCalls permissions live respond memory old 0 vm main (regs 5) 0x5000
        (regs 14) (invoke s 0x5000) PushExample.tokens.length := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨separate (by decide) (by decide) (by decide), prior 5,
    ⟨dropLive.original, dropLive.link, dropLive.stack, dropLive.engine, priorSpan (by decide)⟩,
    conversion _, fun t _ _ => ⟨prior 5, ZeroNop.rejectLive, conversion t⟩⟩

/-- The represented caller satisfies every linked constructor and
execution premise for the two pushes with all flags off. -/
theorem machine :
    PushSequenceEntry permissions live respond memory regs .unknown old 0 0x5000 entry
      PushExample.bytes PushExample.tokens.length := by
  have link : readLE memory (regs 4) 8 = 0x5000 := Segment.readField (i := 17) ordered rfl
  refine ⟨by decide, setup, by decide, by decide, by decide, by decide, rfl, rfl,
    by rw [link]; decide, objects, clear, free, parser, unlocking, locking, rfl,
    stackSetup, stackAllocations, transaction, ?_, ?_, ?_, ?_, by decide, calls⟩
  · exact ⟨reload 24 rfl (text 24 rfl (by decide +kernel)),
      reload 25 rfl (text 25 rfl (by decide +kernel)),
      reload 23 rfl (text 23 rfl (by decide +kernel))⟩
  · exact ⟨reload 21 rfl (text 21 rfl (by decide +kernel)),
      reload 27 rfl (text 27 rfl (by decide +kernel)),
      reload 41 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩
  · exact ⟨reload 32 rfl (text 32 rfl (by decide +kernel)),
      reload 18 rfl (text 18 rfl (by decide +kernel)),
      reload 40 rfl (descriptor 40 rfl (by decide +kernel))⟩
  · exact ⟨reload 22 rfl (text 22 rfl (by decide +kernel)),
      reload 30 rfl (text 30 rfl (by decide +kernel)),
      reload 31 rfl (text 31 rfl (by decide +kernel))⟩

/-- The checked AMD64 return agrees with scriptCheck on input zero. -/
theorem agrees :
    PushSequenceRun permissions live respond memory regs .unknown old 0 entry.script entry.cap
      0x5000 PushExample.tokens.length
      (Script.scriptCheck PositiveExample.flags PushExample.coins PositiveExample.index
        PositiveExample.tx) :=
  Execute.returns_pushSequence PositiveExample.flags PushExample.ordered PushExample.selected.1
    PushExample.selected.2.2 PushExample.selected.2.1 PushExample.pk PushExample.seq
    (by decide) (by decide) (by decide) PositiveExample.allowed entry machine

/-- The caller sees a nil error after popping the second payload. -/
theorem accepted :
    PushSequenceRun permissions live respond memory regs .unknown old 0 entry.script entry.cap
      0x5000 2 true := by
  rw [← PushExample.accepted]
  exact agrees

end BtcLean.Impl.ISA.X86.EngineWitness.Push
