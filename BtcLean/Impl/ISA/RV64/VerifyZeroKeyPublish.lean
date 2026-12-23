import BtcLean.Impl.ISA.RV64.VerifyBackupPublish
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPlace
import BtcLean.Impl.ISA.RV64.VerifyZeroKeySupply
import BtcLean.Impl.ISA.RV64.VerifyVectorInverse

/-!
  # Replacing the duplicate with its digest

  Checked claims:
  * The digest replaces the key copy above the signature and the empty key.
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
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {signature : Script.Token}
open SequencePool (headers payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {u v w : State}
variable {y out : State}
open KeyHash (EmptyStacked EmptyHistory poppedFrame clearedFrame reservedFrame)

/-- The measured pop, allocation, transfer and release give the
three-slot stack with HASH160 on top. All writes are outside the
verifier's selector, saved vector and saved buffers. -/
theorem ZeroKeyHashEntry.publish (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out) :
    ∃ y, EmptyStacked (firstPtr signature.data) 0 (headers 4) 0 signature.data [] out y ∧
      readLE y.mem (sp + 8) 8 = readLE out.mem (sp + 8) 8 ∧
      KeepsRegion out.mem y.mem (sp + 80) 24 ∧ KeepsRegion out.mem y.mem Flagged.backup 3072 := by
  have history := h.history size done
  obtain ⟨b, allocated, _⟩ := done.result.allocateEmpty history size
    (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1 (by decide)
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
    (KeyHash.retained (firstPtr signature.data) 0 (headers 4) signature.data [])
    (by decide : Flagged.backup.toNat + 3072 ≤ 2 ^ 64)
  have endGap : DisjointRead (sp + 64) 8 Flagged.backup 3072 := away (by decide)
  have vac : DisjointRead (headers 4 + 48) 24 Flagged.backup 3072 := away (by decide)
  have privateGap : DisjointRead VerifySequencePool.tag 8 Flagged.backup 3072 := away (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := allocated
  rw [back.read (endGap.field i k hi) (vac.field i k hi), keep.read (reserve.field i k hi),
    reservedFrame _ _ (vac.field i k hi), mem, KeyHash.stampedFrame _ _ (privateGap.field i k hi),
    clearedFrame _ _ (vac.field i k hi),
    poppedFrame _ _ (endGap.field i k hi)]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
