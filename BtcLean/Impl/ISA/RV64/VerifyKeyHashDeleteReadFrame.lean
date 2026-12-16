import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReader

/-!
  # Frame of the nested RV64 deletion reader

  Grouping the reader writes into one interval below the temporary
  script leaves the result and all saved registers available.

  Checked claims:
  * readerFrame bounds all reader writes within the original scratch area.
  * DeleteView.read updates only the cursor in the scanner invariant.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


/-- The frame, iterator and opcode all lie in the reserved scratch area. -/
theorem readerFrame (same : readArea.Preserved 112 m heap) :
    Framed m heap deleteScratch 336 :=
  fun _ _ gap => same _ _ ⟨gap.storeField 0 112 (by decide),
    gap.storeField 176 8 (by decide), gap.storeField 172 4 (by decide)⟩

private theorem saveReader (same : readArea.Preserved 112 m heap)
    (h : DeleteSaved r m) : DeleteSaved r heap := by
  have frame : Framed m heap deleteScratch 184 :=
    fun _ _ gap => same _ _ ⟨gap.storeField 0 112 (by decide),
      gap.storeField 176 8 (by decide), gap.storeField 172 4 (by decide)⟩
  unfold Framed at frame
  simpa (disch := exact away (by decide)) only [DeleteSaved, frame] using h

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader preserves the temporary script, both inputs and all
saved registers. Only the cursor in the loop invariant changes. -/
theorem DeleteView.read (h : DeleteView hash signature kept data r idx m)
    (same : readArea.Preserved 112 m heap) (fit : kept.length ≤ 25)
    (cursor : readLE heap (deleteFrame + 64) 8 = lockAt n) :
    DeleteView hash signature kept data r n heap := by
  refine ⟨h.inputs.after (readerFrame same), saveReader same h.saved, ?_, ?_⟩
  · obtain ⟨a, b, _, c⟩ := h.locals
    refine ⟨?_, ?_, cursor, ?_⟩
    all_goals
      rwa [same _ _ ⟨away (by decide), away (by decide), away (by decide)⟩]
  · have low : Framed m heap deleteScratch 184 :=
      fun _ _ gap => same _ _ ⟨gap.storeField 0 112 (by decide),
        gap.storeField 176 8 (by decide), gap.storeField 172 4 (by decide)⟩
    have apart : DisjointRead deleteScratch 184 (resultAt 0) 25 := away (by decide)
    exact h.result.after fun _ hi => low.byte apart (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
