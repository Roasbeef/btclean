import BtcLean.Impl.ISA.X86.VerifySequenceExampleRuntime
import BtcLean.Impl.ISA.Spend.SequenceAgreement

/-!
  # A closed entry for the x86-64 sequence verifier

  The general sequence entry uses the same caller, script,
  permissions, guard and responder as the two-item example. Its
  release contract follows from the actual reached allocation
  history.

  Checked claims:
  * The general interpreter's result identifies both payloads and the array.
  * The concrete entry supplies each required release, including the array at capacity.
-/

namespace BtcLean.Impl.ISA.X86.VerifySequenceExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.StackItems (Items withItems)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend
open VerifyWitness (sp low regs)
open VerifyPairExample
open Eval.Payload.Sequence
open Tokenizer (word)

set_option maxRecDepth 65536

/-- At the interpreter return the two concrete items occupy a
two-slot array and the reader has already been released. -/
theorem storage {s t : State} {array : Word} {capacity : Nat} {items : Items}
    (run : Verify.SequencePushed permissions live respond 0 0x5300 sp low 0x6000
      (regs 9) (regs 6) (regs 6 + 5) PushExample.bytes array capacity items
      PushExample.tokens s t) : array = 0x29400 ∧ capacity = 2 ∧ items = values := by
  obtain ⟨_, _, ⟨h, path, done, first, count, slots, _⟩, _⟩ := run.1
  rw [exhausted path done] at first count slots
  exact ⟨first.symm, count.symm, slots.symm⟩

/-- The three remaining sized deletes accept both one-byte payloads
in order and then the entire 48-byte header allocation. -/
theorem stackReleases (start : State) :
    Verify.StackReleases permissions live respond (0 + coreAMD64VerifyScriptBase)
      sp 0x29400 2 values start := by
  refine ⟨?_, fun _ _ _ => ⟨?_, fun _ _ _ => ?_⟩⟩
  all_goals
    rintro _ call ⟨_, ⟨pc, _, stack, link, ptr, size, _⟩, _⟩
    refine ⟨_, ?_, resumed _ _ 0⟩
    change readLE call.mem (sp + 1864) 8 = _ at link
    simp only [respond, pc, stack, link, ptr, size]
    rfl

/-- The same deterministic service handles the interpreter and
the caller's stack releases for every reached request. -/
theorem sequenceRuntime :
    Verify.SequenceRuntime permissions live live respond 0 0x5300 sp low 0x6000 0xc0ffee
      (regs 6) (regs 6 + 5) regs .unknown memory PushExample.bytes PushExample.tokens := by
  intro s _ _
  refine ⟨interpreter s, ?_⟩
  intro array capacity items t start run _ _
  obtain ⟨rfl, rfl, rfl⟩ := storage run
  exact stackReleases start

/-- The five locking bytes and original ABI meet the general sequence
entry without assuming an interpreter run or a verifier result. -/
theorem entry :
    Verify.SequenceEntry permissions live live respond memory regs .unknown
      0 sp low 0x6000 0x5000 0x5300 (regs 6) (regs 6 + 5) PushExample.bytes PushExample.tokens
      PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) :=
  ⟨0xc0ffee, context, ready, rfl, incoming, rfl, rfl, empty, locking,
    held (by decide) (by decide), separate (by decide) (by decide) (by decide),
    readable (by decide), held (by decide +kernel) (by decide +kernel), resources,
    held (by decide +kernel) (by decide +kernel), suffix, sequenceRuntime⟩

end BtcLean.Impl.ISA.X86.VerifySequenceExample
