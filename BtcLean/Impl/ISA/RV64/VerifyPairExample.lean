import BtcLean.Impl.ISA.RV64.VerifyPairExampleRelease

/-!
  # A closed RV64 verifier run for the two-push example

  The spent output, selected input and flags are exactly the values
  used in the two btcd runs. The first payload is zero. The verifier
  checks the second payload and returns success after all releases.

  Checked claims:
  * The fixture supplies every input of the two-push verifier theorem.
  * The verdict is the independent scriptCheck result, which is true.
  * Both stack bytes, return address, cleared status and verdict are concrete.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

/-- The empty unlocking script and two-push spent output have a
fully specified RV64 machine entry and runtime. -/
theorem entry :
    PairEntry permissions live live respond memory regs 0 sp low fill 0x5300 PushExample.bytes
      first second PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) :=
  entryOfRuntime fills resources

/-- The actual RV64 return agrees with the independent script check
for the selected input of the shared example. -/
theorem agrees :
    PairRun permissions live live respond memory regs 0 sp low fill 0x5300 first.data second.data
      (Script.scriptCheck PositiveExample.flags PushExample.coins PositiveExample.index
        PositiveExample.tx) := by
  obtain ⟨guard, key, data, stop, code, space, env, runtime, init, stack, link, off, minimal, sig,
    pk, gap, obj, apart, read, view, script, image, maximum, inputs, after, lib, dataTable,
    library, heap⟩ := entry
  exact Verify.returns_pair (flags := PositiveExample.flags) PushExample.ordered
    PushExample.selected.1 PushExample.selected.2.2 PushExample.selected.2.1 PushExample.pk
    decoded.1 (by decide) (by decide) decoded.2 (by decide) (by decide)
    code space env runtime init stack link off minimal sig pk gap obj apart read view script
    image maximum inputs after lib dataTable library heap

/-- Both payloads reach the verifier and the second makes it accept. -/
theorem accepted :
    PairRun permissions live live respond memory regs 0 sp low fill 0x5300 [0] [1] true := by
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
      PairPushed permissions live respond coreRV64EvalScriptBase 0x5300 sp
        0x5800 0x5000 0x9400 0x9600 [0] [1] s t ∧
      readLE t.mem 0x9400 8 = 0x5800 ∧ readLE t.mem 0x9418 8 = 0x9600 ∧
      t.mem 0x5800 = 0 ∧ t.mem 0x9600 = 1 ∧ CheckedTrace permissions t u ∧
      ThroughPair permissions live respond coreRV64VerifyScriptBase sp 0x9400 0x5800 0x9600 1 1 u
        (fun out => Returned regs live memory sp low true 0 out ∧ out.pc = 0x6200 ∧
          out.regs 10 = 1 ∧ (readLE out.mem 0x4000 4).truncate 32 = 0) := by
  obtain ⟨s, t, u, ptr, dest, array, addr, start, run, scan, finish⟩ := accepted
  obtain ⟨v, _, _, path, _⟩ := run.1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := addresses path
  obtain ⟨_, _, _, _, one, two, _⟩ := run.2
  obtain ⟨beginAt, back, trace, site, releases, last, out, tail, ret, step, done⟩ := finish
  exact ⟨sentinel, s, t, u, start, run, one.1.1, two.1.1, one.2 0 (by decide),
    two.2 0 (by decide), scan, beginAt, back, trace, site, releases, last, out, tail,
    ret, step, done, done.1, done.2.2.1, done.2.2.2.1 (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifyPairExample
