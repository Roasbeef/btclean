import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDecisionData
import BtcLean.Impl.ISA.X86.VerifyUnlockDigestChanges

/-!
  # The saved x86-64 caller through digest writes

  The writer can use a deeper stack than the checker setup. Bound the
  whole interval once and prove directly that the verifier frame and
  conditional saved stack survive.

  Checked claims:
  * Both digest paths preserve the saved P2SH stack and original caller.
  * The consensus word, return link and guard are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t d y : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

open BtcLean.Impl.ISA.SpendImages

/-- Even the deeper writer scratch space lies below every saved
caller field, both alternate-stack slots and the optional backup. -/
theorem CheckCaller.belowWriter {m heap : Memory}
    (h : CheckCaller flags signature key origin m)
    (frame : Scan.Framed m heap 0x26058 5112) :
    CheckCaller flags signature key origin heap := by
  obtain ⟨⟨inputs, word, saved, caller⟩, fields⟩ := h
  unfold Scan.Framed at frame
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Eval.InputSlots, frame]
    exact inputs
  · rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    exact word
  · refine ⟨?_, ?_, fun bit => (saved.2.2 bit).preserve ?_⟩
    · rw [frame _ _ (separate (by decide) (by decide) (by decide))]
      exact saved.1
    · simp (disch := exact separate (by decide) (by decide) (by decide)) only
        [Core.Output.Header, frame]
      exact saved.2.1
    exact fun _ _ _ gap => frame _ _ (gap _ _ (held (by decide)))
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [CallerFrame, Eval.Retained, Verify.Saved, Verify.Inputs, frame]
    exact caller
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [Core.Output.Header, frame]
  exact fields

/-- The hash decision, any writer scratch space and the final digest
fit in one interval below the caller. -/
theorem MethodDecision.frame
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (changes : DigestChanges d.mem y.mem) : Scan.Framed t.mem y.mem 0x26058 5112 :=
  fun _ _ gap => (changes _ _ (gap.storeField 0 4944 (by decide))
    (gap.storeField 5080 32 (by decide))).trans
      (h.choice.frame _ _ (gap.storeField 4216 792 (by decide)))

/-- The checker link, guard and saved consensus bits remain available
after either digest path. -/
theorem MethodDecision.caller
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (changes : DigestChanges d.mem y.mem) (good : Spend.HasKeyShape key) :
    CheckCaller flags signature key origin y.mem ∧
      readLE y.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags ∧
      readLE y.mem (checkerSP + 216) 8 = coreAMD64EvalCheckSigBase + 716 ∧
      readLE y.mem (checkerSP + 152) 8 = readLE y.mem (0x6000 + 40) 8 := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have frame := h.frame changes
  obtain ⟨caller, kept⟩ := h.entry.reached.caller good
  refine ⟨caller.belowWriter frame, ?_⟩
  unfold Scan.Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact kept

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
