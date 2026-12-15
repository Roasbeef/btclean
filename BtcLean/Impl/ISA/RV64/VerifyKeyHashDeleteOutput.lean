import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeletePublished
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteLeave

/-!
  # The visible result of RV64 signature deletion

  The caller observes the length and logical bytes in its original
  locking object. All other caller reads avoid only the two nested
  frames and the 32-byte assignment destination.

  Checked claims:
  * DeleteOutput.guard preserves the caller's stack guard.
  * DeleteSaved.publish retains the return frame across both final stores.
  * DeleteOutput.shortened recovers the exact four-byte caller object.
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


/-- Reads outside the nested frames and the caller's first script
object are unchanged across the scan and optional publication. -/
def DeleteFrame (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead deleteScratch 336 a k → DisjointRead (lockAt 0) 32 a k →
    readLE heap a k = readLE m a k

/-- The original object carries exactly the declared script and
length after the deletion routine has updated the caller. -/
structure DeleteOutput (kept : List UInt8) (m heap : Memory) : Prop where
  /-- The caller receives a bounded change to its frame. -/
  frame : DeleteFrame m heap
  /-- The inline size field records the new logical length. -/
  length : readLE heap (checkFrame + 84) 4 = word kept.length
  /-- The visible bytes agree with the retained script. -/
  script : Core.ScriptRange heap (lockAt 0) (lockAt kept.length) kept

/-- The guard checked by the scanner has the same value as on entry. -/
theorem DeleteOutput.guard (h : DeleteOutput kept m heap) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    readLE heap 0x6028 8 = 0xc0ffee :=
  (h.frame _ _ (away (by decide)) (away (by decide))).trans guard

/-- The count update and inline result assignment leave all saved
registers and the canary in the deletion frame untouched. -/
theorem DeleteSaved.publish (h : DeleteSaved r m) :
    DeleteSaved r (publishInline (deleteCount m 4)) := by
  have saved := h.after (heap := deleteCount m 4)
    (fun _ _ gap => deleteCount_frame _ _ _ _ (gap.storeField 100 4 (by decide)))
  have same := publishInline_frame (deleteCount m 4)
  unfold Framed at same
  simpa (disch := exact away (by decide)) only [DeleteSaved, same] using saved

/-- Publishing the four-byte result preserves every other caller
field, including the script containing the signature push. -/
theorem DeleteOutput.shortened (path : Framed m heap deleteScratch 336)
    (result : Core.ScriptRange heap (resultAt 0) (resultAt 4) [118, 169, 136, 172]) :
    DeleteOutput [118, 169, 136, 172] m (publishInline (deleteCount heap 4)) := by
  have update := deleteCount_frame heap 4
  have apart : DisjointRead (deleteFrame + 100) 4 (resultAt 0) 4 := away (by decide)
  refine ⟨?_, publishInline_count _, publishInline_bytes
    (result.after fun _ hi => update.byte apart hi)⟩
  intro a k gap outside
  exact (publishInline_frame _ _ _ outside).trans
    ((update _ _ (gap.storeField 212 4 (by decide))).trans (path _ _ gap))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
