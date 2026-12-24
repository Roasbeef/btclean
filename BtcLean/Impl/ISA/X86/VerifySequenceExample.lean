import BtcLean.Impl.ISA.X86.VerifySequenceExampleEntry

/-!
  # The general x86-64 verifier on the two-push example

  The general sequence theorem starts from the original verifier
  entry. Its interpreter allocates the two concrete payloads and
  the verifier tests the second one. All stack releases precede
  the return to the saved caller.

  Checked claims:
  * The selected input passes scriptCheck and the general verifier.
  * The copied headers and bytes, caller PC, RAX and status have the expected values.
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

open Verify (SequenceRun SequencePushed ThroughStack Returned)

/-- The general checked sequence run agrees with the independent
script check of the first input of the three-input transaction. -/
theorem agrees :
    SequenceRun permissions live live respond memory regs .unknown 0 sp low 0x6000 0x5000
      0x5300 (regs 6) (regs 6 + 5) PushExample.bytes PushExample.tokens
      (Script.scriptCheck PositiveExample.flags PushExample.coins
        PositiveExample.index PositiveExample.tx) := by
  obtain ⟨_, ctx, warm, stack, link, off, minimal, sig, pk, span, gap, read, text, copy,
    image, flags, calls⟩ := entry
  exact Verify.returns_sequence (flags := PositiveExample.flags) PushExample.ordered
    PushExample.selected.1 PushExample.selected.2.2 PushExample.selected.2.1 PushExample.pk
    PushExample.seq (by decide) (by decide) ctx warm stack link off minimal sig pk span gap
    read text copy image flags calls

/-- The linked verifier accepts the concrete five locking bytes. -/
theorem accepted :
    SequenceRun permissions live live respond memory regs .unknown 0 sp low 0x6000 0x5000
      0x5300 (regs 6) (regs 6 + 5) PushExample.bytes PushExample.tokens true := by
  rw [← PushExample.accepted]
  exact agrees

/-- At interpreter return both vector headers and both single-byte
payloads are still present. After the caller releases them, RAX is
one and the original status sentinel is zero at the saved return PC. -/
theorem readbacks :
    readLE memory 0x4000 4 = 0xffffffff ∧
    ∃ s t u,
      CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, regs, .unknown, memory, 0x6000⟩ s ∧
      SequencePushed permissions live respond 0 0x5300 sp low 0x6000 0x4000
        (regs 6) (regs 6 + 5) PushExample.bytes 0x29400 2 values PushExample.tokens s t ∧
      readLE t.mem (s.regs 7) 8 = 0x29400 ∧ readLE t.mem (s.regs 7 + 8) 8 = 0x29430 ∧
      readLE t.mem (s.regs 7 + 16) 8 = 0x29430 ∧
      readLE t.mem 0x29400 8 = 0x5800 ∧ readLE t.mem 0x29418 8 = 0x29600 ∧
      t.mem 0x5800 = 0 ∧ t.mem 0x29600 = 1 ∧ CheckedTrace permissions t u ∧
      ThroughStack permissions live respond coreAMD64VerifyScriptBase sp 0x29400 2 values u
        (fun out => Returned regs live memory sp low 0x6000 0x5000 true 0 out ∧
          out.pc = 0x5000 ∧ out.regs 0 = 1 ∧ (readLE out.mem 0x4000 4).truncate 32 = 0) := by
  obtain ⟨s, t, u, array, capacity, items, start, run, scan, finish⟩ := accepted
  obtain ⟨rfl, rfl, rfl⟩ := storage run
  obtain ⟨_, _, _, _, header, _, ⟨contents, _⟩, _⟩ := run.2.2
  unfold values at contents
  have one := contents.head
  have two := contents.tail.head
  obtain ⟨beginAt, back, trace, site, drops, last, out, tail, ret, step, done⟩ := finish
  exact ⟨by decide +kernel, s, t, u, start, run, header.1, header.2.1, header.2.2,
    one.1.1, two.1.1, one.2 0 (by decide), two.2 0 (by decide), scan,
    beginAt, back, trace, site, drops, last, out, tail, ret, step,
    done, done.1, done.2.2.2.1, done.2.2.2.2.1 (by decide)⟩

end BtcLean.Impl.ISA.X86.VerifySequenceExample
