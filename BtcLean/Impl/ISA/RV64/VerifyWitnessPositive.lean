import BtcLean.Impl.ISA.RV64.VerifyWitnessNumeric
import BtcLean.Impl.ISA.Spend.PositiveAgreement
import BtcLean.Impl.ISA.Spend.PositiveExample

/-!
  # A reachable RV64 Core VerifyScript entry

  Core receives the inline scripts selected by PositiveExample. Its
  witness argument is null, its flags are clear and its error pointer
  is nonnull. The addresses and external responses follow the direct
  operator new replay in CoreSpendCheck.

  Checked claims:
  * The complete entry satisfies Verify.PositiveEntry.
  * The linked VerifyScript run agrees with scriptCheck on input zero
    and accepts. The independent selection proofs supply both scripts.
  * EvalScript returns the encoded byte one. The checked verifier
    returns one in a0 and replaces the original status sentinel with zero.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval separate)
open BtcLean.Impl.ISA.RV64.Verify
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 16384

open BtcLean.Impl.ISA.Spend
open Eval.Numeric (Both Success)

/-- Both template functions and sized delete remain available after
the interpreter. The caller's flag bits and omitted witness agree
with the selected transaction input. -/
theorem suffix : Suffix permissions live live memory 0 sp low 0x6028 regs
    PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) :=
  ⟨fun _ h => h, kept (by decide +kernel), text 13 rfl (by decide +kernel),
    text 15 rfl (by decide +kernel), text 16 rfl (by decide +kernel),
    ⟨kept (by decide), away (by decide), outside (by decide)⟩,
    ⟨kept (by decide), away (by decide), outside (by decide)⟩,
    fun _ => PositiveExample.emptyWitness, (fun h => by cases h),
    ⟨kept (by decide), away (by decide)⟩, ⟨kept (by decide), fun _ => kept (by decide)⟩,
    kept (by decide), by decide, by decide, (fun h => by cases h), by decide⟩

/-- The inline OP_1 fixture satisfies the image, guard, stack, script,
flag and runtime hypotheses of the linked verifier. -/
theorem positiveEntry :
    PositiveEntry permissions live live respond memory regs 0 sp low fill 81 1
      PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) :=
  ⟨0x6028, 0xc0ffee, regs 11, 0x3001, loaded, frames, environment, fills, ready,
    rfl, by decide, by decide, unlocking, locking, numeric, suffix, heap regs memory 0x6028⟩

/-- The checked RV64 VerifyScript return agrees with the independent
scriptCheck verdict at the first input of the three-input example. -/
theorem agrees :
    PositiveRun permissions live live respond memory regs 0 sp low fill 1
      (Script.scriptCheck PositiveExample.flags PositiveExample.coins PositiveExample.index
        PositiveExample.tx) := by
  obtain ⟨guard, key, data, stop, code, framesReady, env, runtime, init, top, link, off, sig, pk,
    num, after, calls⟩ := positiveEntry
  exact Verify.returns_positive (n := 1) (flags := PositiveExample.flags)
    PositiveExample.ordered PositiveExample.selected PositiveExample.spent PositiveExample.sig
    PositiveExample.pk (by decide) (by decide) (by decide) code framesReady env runtime init
    top link off sig pk num after calls

/-- The checked RV64 VerifyScript run accepts this example. -/
theorem positiveRun :
    PositiveRun permissions live live respond memory regs 0 sp low fill 1 true := by
  rw [← PositiveExample.accepted]
  exact agrees

/-- The interpreter returns one encoded byte at the first allocation.
After releasing both allocations the verifier returns to its caller
with a0 equal to one and the status word cleared. -/
theorem readbacks :
    readLE memory 0x4000 4 = 0xffffffff ∧
    ∃ s t u,
      Memset.Via permissions fill respond [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨coreRV64VerifyScriptBase, regs, memory⟩ s ∧
      Both permissions live respond (coreRV64EvalScriptBase + 1318) low 0x5500 0x5600 s t ∧
      Success permissions live s.regs s.mem low (child sp) 1 0x5500 0x5600 t ∧
      t.mem 0x5500 = 1 ∧ CheckedTrace permissions t u ∧
      ThroughCleanup permissions live respond coreRV64VerifyScriptBase sp 0x5600 0x5500 1 u
        (fun out => Returned regs live memory sp low true 0 out ∧ out.pc = 0x5000 ∧
          out.regs 10 = 1 ∧ (readLE out.mem 0x4000 4).truncate 32 = 0) := by
  obtain ⟨s, t, u, buf, fresh, prefixRun, path, done, trace, cleanup⟩ := positiveRun
  obtain ⟨rfl, rfl⟩ := pointers path
  have item : t.mem 0x5500 = 1 := by
    have encoded := done.2.2.2.2.2.2.1.2 0 (by decide +kernel)
    rw [show (0x5500 : Word) + Tokenizer.word 0 = 0x5500 from rfl] at encoded
    exact encoded.trans (by decide +kernel)
  obtain ⟨start, mid, back, run, pc, payloadPath, release, before, out,
    tail, ret, last, result⟩ := cleanup
  exact ⟨sentinel, s, t, u, prefixRun, path, done, item, trace, start, mid, back, run, pc,
    payloadPath, release, before, out, tail, ret, last, result, result.1, result.2.2.1,
    result.2.2.2.1 (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifyWitness
