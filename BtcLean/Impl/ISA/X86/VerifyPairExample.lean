import BtcLean.Impl.ISA.X86.VerifyPairExampleEntry

/-!
  # The x86-64 Core return for the two-push example

  After releasing the reader, EvalScript returns with both copied
  items still live. The verifier tests the second item and clears
  the nonzero status sentinel.

  Checked claims:
  * The verifier accepts input zero and agrees with scriptCheck.
  * The first payload is zero and the second is one. The saved
    link, RAX and optional status have their expected values.
-/

namespace BtcLean.Impl.ISA.X86.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low regs)
open Eval.Payload (withBuffer withStack appending)
open StackCopy (withHeader DataAllocation)
open Tokenizer (word)
open VerifyWitness (resume)
open Eval.Numeric (ViaNew)
open BtcLean.Impl.ISA.Spend
open Verify (PairEntry PairRun PairPushed ThroughPair Returned)

set_option maxRecDepth 65536

/-- The checked machine run returns the independent verdict for
the first input of the three-input transaction. -/
theorem agrees :
    PairRun permissions live live respond memory regs .unknown 0 sp low 0x6000 0x5000 0x5300
      first.data second.data (Script.scriptCheck PositiveExample.flags PushExample.coins
        PositiveExample.index PositiveExample.tx) := by
  obtain ⟨_, _, _, ctx, ready, stack, link, off, minimal, sig, pk, span, gap, read, reader,
    copy, image, suffix, lib, heap⟩ := entry
  exact Verify.returns_pair (flags := PositiveExample.flags) PushExample.ordered
    PushExample.selected.1 PushExample.selected.2.2 PushExample.selected.2.1 PushExample.pk
    decoded.1 (by decide) (by decide) decoded.2 (by decide) (by decide)
    ctx ready stack link off minimal sig pk span gap read reader copy image suffix lib heap

/-- The verifier checks both pushes and accepts at the caller return. -/
theorem accepted :
    PairRun permissions live live respond memory regs .unknown 0 sp low 0x6000 0x5000 0x5300
      [0] [1] true := by
  rw [← PushExample.accepted]
  exact agrees

/-- On interpreter return, the two headers point to distinct one-byte
allocations with values zero and one. After cleanup the caller sees
RAX set to one and the status word cleared at the saved return PC. -/
theorem readbacks :
    readLE memory 0x4000 4 = 0xffffffff ∧
    ∃ s t u,
      CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, regs, .unknown, memory, 0x6000⟩ s ∧
      PairPushed permissions live respond 0 0x5300 sp low 0x6000 0x4000
        0x5800 0x4900 0x29400 0x29600 [0] [1] s t ∧
      readLE t.mem 0x29400 8 = 0x5800 ∧ readLE t.mem 0x29418 8 = 0x29600 ∧
      t.mem 0x5800 = 0 ∧ t.mem 0x29600 = 1 ∧ CheckedTrace permissions t u ∧
      ThroughPair permissions live respond coreAMD64VerifyScriptBase sp 0x29400 0x5800 0x29600 1 1 u
        (fun out => Returned regs live memory sp low 0x6000 0x5000 true 0 out ∧
          out.pc = 0x5000 ∧ out.regs 0 = 1 ∧ (readLE out.mem 0x4000 4).truncate 32 = 0) := by
  obtain ⟨s, t, u, ptr, dest, block, addr, start, run, scan, finish⟩ := accepted
  obtain ⟨_, _, _, _, _, _, path, _⟩ := run.1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := afterGrowth path
  obtain ⟨_, _, _, _, _, _, one, two, _⟩ := run.2
  obtain ⟨beginAt, trace, site, v, back, drops, release, last, out, tail, ret, step, done⟩ :=
    finish
  exact ⟨by decide +kernel, s, t, u, start, run, one.1.1, two.1.1, one.2 0 (by decide),
    two.2 0 (by decide), scan, beginAt, trace, site, v, back, drops, release, last, out,
    tail, ret, step, done, done.1, done.2.2.2.1, done.2.2.2.2.1 (by decide)⟩

end BtcLean.Impl.ISA.X86.VerifyPairExample
