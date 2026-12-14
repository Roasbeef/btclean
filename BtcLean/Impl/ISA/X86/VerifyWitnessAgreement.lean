import BtcLean.Impl.ISA.X86.VerifyWitnessNumeric
import BtcLean.Impl.ISA.Spend.PositiveAgreement
import BtcLean.Impl.ISA.Spend.PositiveExample

/-!
  # A concrete Core x86-64 return for the shared OP_1 example

  The selected scripts are the empty scriptSig and OP_1 scriptPubKey
  at input zero. Core receives the scripts directly. The transaction
  and ordered coin list identify this particular call to scriptCheck.

  Checked claims:
  * The mapped symbols, caller data and pure heap responder satisfy
    the x86-64 PositiveEntry used by Spend.agree_positive.
  * The checked verifier run with two allocations and two releases
    returns the accepted scriptCheck verdict for the selected input.
-/

namespace BtcLean.Impl.ISA.X86.VerifyWitness

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 65536

/-- All caller ranges used after the two allocations remain live.
The caller supplies no witness and enables no policy flags. -/
theorem suffix : Verify.Suffix permissions live live memory 0 sp low 0x6000 regs
    PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) where
  subset := fun _ h => h
  text := by
    refine ⟨?_, executable (by decide) (by decide +kernel),
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
    rw [Verify.verdictCode_eq]
    exact region_mapped verifier 0 2080
  image := held (by decide +kernel) (by decide +kernel)
  p2sh := ⟨⟨Segment.mapped (i := 12) ordered rfl, executable (by decide) (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel)⟩,
    held (by decide +kernel) (by decide +kernel)⟩
  program := ⟨⟨Segment.mapped (i := 14) ordered rfl, executable (by decide) (by decide +kernel),
    separate (by decide) (by decide +kernel) (by decide +kernel)⟩,
    held (by decide +kernel) (by decide +kernel)⟩
  release := ⟨Segment.mapped (i := 15) ordered rfl, executable (by decide) (by decide +kernel),
    held (by decide +kernel) (by decide +kernel)⟩
  frame := held (by decide) (by decide)
  active := held (by decide) (by decide)
  key := ⟨held (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  status := fun _ => held (by decide) (by decide)
  script := ⟨held (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  omitted := fun _ => PositiveExample.emptyWitness
  vector := fun h => False.elim (Bool.false_ne_true h)
  flag := rfl
  bit := rfl
  valid := fun h => False.elim (Bool.false_ne_true h)
  off := rfl

/-- The concrete machine image meets every x86-64 verifier hypothesis
for the shared spend with all flags off. -/
theorem positiveEntry :
    Verify.PositiveEntry permissions live live respond memory regs .unknown
      0 sp low 0x6000 0x5000 0x51 1 PositiveExample.flags
      (PositiveExample.tx.inputWitness PositiveExample.index) :=
  ⟨0xc0ffee, regs 6, regs 6 + 1, context, ready, rfl, incoming, rfl, empty,
    locking, push, suffix, heap _ _ _ _⟩

/-- The Core x86-64 verifier and its two interpreter calls return the
scriptCheck verdict for input zero and the matching ordered coin. -/
theorem agrees :
    Verify.PositiveRun permissions live live respond memory regs .unknown 0 sp low 0x6000
      0x5000 1 (Script.scriptCheck PositiveExample.flags PositiveExample.coins
        PositiveExample.index PositiveExample.tx) := by
  obtain ⟨_, _, _, ctx, warm, stack, ret, off, sig, pk, num, env, runtime⟩ := positiveEntry
  exact Verify.returns_positive PositiveExample.ordered PositiveExample.selected
    PositiveExample.spent PositiveExample.sig PositiveExample.pk (by decide) (by decide)
    rfl ctx warm stack ret off sig pk num env runtime

/-- The concrete Core x86-64 execution accepts the selected spend. -/
theorem positiveRun :
    Verify.PositiveRun permissions live live respond memory regs .unknown 0 sp low 0x6000
      0x5000 1 true := by
  rw [← PositiveExample.accepted]
  exact agrees

end BtcLean.Impl.ISA.X86.VerifyWitness
