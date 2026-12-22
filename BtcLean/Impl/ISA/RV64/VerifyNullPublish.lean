import BtcLean.Impl.ISA.RV64.VerifyBackupPublish
import BtcLean.Impl.ISA.RV64.VerifyNullHashThrough
import BtcLean.Impl.ISA.RV64.VerifyVectorInverse

/-!
  # Replacing the duplicate with its digest

  Checked claims:
  * The digest replaces the key copy above the null entry and key.
  * The selector and all saved words survive the same path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State}
open VerifySequenceFixture (live bounded kept)
open VerifyWitness (away)
open SequencePool (headers)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {key : Script.Token}
open SequencePool (payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {u v w : State} {fresh : Word}
variable {y out : State}
open KeyHash (VectorStacked VectorHandlerHistory poppedFrame clearedFrame reservedFrame)

/-- The actual flagged calls supply the growth and read history of
the common digest replacement proof. -/
theorem NullHashEntry.history (h : NullHashEntry flags sig hash key array fresh s t)
    (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out) :
    VectorHandlerHistory sig hash [] key.data 0 (payload 1) array fresh out := by
  obtain ⟨w, dup, after⟩ := h.path
  obtain ⟨v, first, step⟩ := dup.path
  refine ⟨t, h.inputs size, done.loop, done.frame, ?_, s, v, w, headers 2,
    lockLive, moreLive, h.lock.keep, first, step, after⟩
  intro _ kb
  exact (Eval.Payload.Initial.earlierZero bounded).append (by decide) kb

/-- The measured pop, allocation, transfer and release give the
three-slot stack with HASH160 on top. All writes are outside the
verifier's selector, saved vector and saved buffers. -/
theorem NullHashEntry.publish (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out) :
    ∃ y, VectorStacked 0 (payload 1) array fresh [] key.data out y ∧
      readLE y.mem (sp + 8) 8 = readLE out.mem (sp + 8) 8 ∧
      KeepsRegion out.mem y.mem (sp + 80) 24 ∧ KeepsRegion out.mem y.mem Flagged.backup 3072 := by
  have history := h.history size done
  obtain ⟨b, allocated⟩ := done.result.allocateFrom history seq.bounds.1 size (by decide)
    seq.bounds.2
  have gap : DisjointRead Flagged.backup 3072 (payload 2) 20 := away (by decide)
  obtain ⟨u, copied, keep⟩ := allocated.vectorCopyFrom history size done.result gap
  obtain ⟨y, back⟩ := copied.vectorReleaseFrom history size done.result
  have run := copied.vectorStacked back done.result
  refine ⟨y, run, run.read (kept (by decide)) (away (by decide)) (away (by decide)), ?_, ?_⟩
  · intro i k hi
    have header : Span live (sp + 80) 24 := kept (by decide)
    have endGap : DisjointRead (sp + 64) 8 (sp + 80) 24 := away (by decide)
    have vac : DisjointRead (headers 4 + 48) 24 (sp + 80) 24 := away (by decide)
    exact run.read (header.field i k hi) (endGap.field i k hi) (vac.field i k hi)
  intro i k hi
  have reserve := StackItems.regionSpan
    (KeyHash.retained 0 (payload 1) array [] key.data)
    (by decide : Flagged.backup.toNat + 3072 ≤ 2 ^ 64)
  have endGap : DisjointRead (sp + 64) 8 Flagged.backup 3072 := away (by decide)
  have vac : DisjointRead (headers 4 + 48) 24 Flagged.backup 3072 := away (by decide)
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := allocated
  rw [back.read (endGap.field i k hi) (vac.field i k hi), keep.read (reserve.field i k hi),
    reservedFrame _ _ (vac.field i k hi), mem, clearedFrame _ _ (vac.field i k hi),
    poppedFrame _ _ (endGap.field i k hi)]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
