import BtcLean.Impl.ISA.RV64.VerifySequenceExampleEntry

/-!
  # An RV64 verifier run through the general sequence loop

  Checked claims:
  * The verifier returns the independent Script verdict on the five locking bytes.
  * The two live slots retain the copied bytes through interpreter return.
  * The caller receives success and status zero after the destructor runs.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifyPairExample
open Verify
open VerifyWitness (sp low fill)

set_option maxRecDepth 65536

/-- The actual RV64 return agrees with the independent script check
for the selected input of the shared example. -/
theorem agrees :
    SequenceRun permissions live live respond memory regs 0 sp low fill 0x5300 PushExample.tokens
      (Script.scriptCheck PositiveExample.flags PushExample.coins PositiveExample.index
        PositiveExample.tx) := by
  obtain ⟨guard, key, data, stop, code, space, env, runtime, init, stack, link, off, minimal, sig,
    pk, gap, obj, apart, read, view, script, image, maximum, inputs, after, dataTable,
    library, heap⟩ := entry
  exact Verify.returns_sequence (flags := PositiveExample.flags) PushExample.ordered
    PushExample.selected.1 PushExample.selected.2.2 PushExample.selected.2.1 PushExample.pk
    PushExample.seq (by decide) (by decide)
    code space env runtime init stack link off minimal sig pk gap obj apart read view script
    image maximum inputs after dataTable library heap

/-- Both payloads reach the verifier and the second makes it accept. -/
theorem accepted :
    SequenceRun permissions live live respond memory regs 0 sp low fill 0x5300 PushExample.tokens
      true := by
  rw [← PushExample.accepted]
  exact agrees

/-- The two exact bytes occupy distinct stack allocations when
the interpreter returns. The verifier then releases both and their
array, returns to 0x6200 with a0 set and clears the status sentinel. -/
theorem readbacks :
    readLE memory 0x4000 4 = 0xffffffff ∧
    ∃ s t u,
      Memset.Via permissions fill respond [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨coreRV64VerifyScriptBase, regs, memory⟩ s ∧
      SequencePushed permissions live respond 0 0x5300 sp 0x9400 2 values PushExample.tokens s t ∧
      readLE t.mem (s.regs 10) 8 = 0x9400 ∧ readLE t.mem (s.regs 10 + 8) 8 = 0x9430 ∧
      readLE t.mem (s.regs 10 + 16) 8 = 0x9430 ∧
      readLE t.mem 0x9400 8 = 0x5800 ∧ readLE t.mem 0x9418 8 = 0x9600 ∧
      t.mem 0x5800 = 0 ∧ t.mem 0x9600 = 1 ∧ CheckedTrace permissions t u ∧
      ThroughStack permissions live respond coreRV64VerifyScriptBase sp 0x9400 2 values u
        (fun out => Returned regs live memory sp low true 0 out ∧ out.pc = 0x6200 ∧
          out.regs 10 = 1 ∧ (readLE out.mem 0x4000 4).truncate 32 = 0) := by
  obtain ⟨s, t, u, array, capacity, items, start, run, scan, finish⟩ := accepted
  obtain ⟨_, _, ⟨_, _, _, path, _⟩, _⟩ := run.1
  obtain ⟨rfl, rfl, rfl, _, _⟩ := two path run.2.1
  obtain ⟨_, _, _, _, header, ⟨contents, _⟩, _⟩ := run.2.2
  have firstSlot := contents.head
  have lastSlot := contents.tail.head
  obtain ⟨beginAt, back, trace, site, releases, last, out, tail, ret, step, done⟩ := finish
  exact ⟨sentinel, s, t, u, start, run, header.1, header.2.1, header.2.2,
    firstSlot.1.1, lastSlot.1.1, firstSlot.2 0 (by decide), lastSlot.2 0 (by decide), scan,
    beginAt, back, trace, site, releases, last, out, tail,
    ret, step, done, done.1, done.2.2.1, done.2.2.2.1 (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySequenceExample
