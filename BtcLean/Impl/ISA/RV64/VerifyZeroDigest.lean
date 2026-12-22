import BtcLean.Impl.ISA.RV64.VerifyNullComplete

/-!
  # Publishing the RV64 key digest with a null signature

  The locking interpreter inherited a null signature and two copies
  of the key. The key length supplies the allocation bounds independently
  of the bytes consumed in the unlocking interpreter.

  Checked claims:
  * The duplicate uses the third payload slot and a four-slot array.
  * Every permitted hash reply returns the digest above the original key.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open Verify
open SequencePool (headers payload Earlier)
open VerifyWitness (sp away)
open VerifySequenceFixture (live bounded kept)
open VerifySequencePool (permissions access)
open Eval.Payload.Sequence (protect)
open KeyHash (VectorStacked poppedFrame clearedFrame reservedFrame)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {s t out : State}
  {sig hash : List UInt8} {flags : Flags} {key : Script.Token} {array fresh : Word}

/-- The linked duplicate uses the doubled four-slot array and the
third payload slot. The active bytes are below the next payload. -/
theorem NullHashEntry.layoutOfBound (h : NullHashEntry flags sig hash key array fresh s t)
    (bound : key.data.length ≤ 520) :
    array = headers 4 ∧ fresh = payload 2 ∧
    Earlier live [(0, []), (payload 1, key.data), (fresh, key.data)] := by
  obtain ⟨_, dup, _⟩ := h.path
  obtain ⟨_, _, step⟩ := dup.path
  have early : Earlier live [(0, []), (payload 1, key.data)] :=
    (Eval.Payload.Initial.earlierZero bounded).append (by decide) bound
  obtain ⟨slots, dest⟩ := VerifySequencePool.hashLayout rfl step
  refine ⟨slots, dest, ?_⟩
  rw [dest]
  exact early.append (by simp) bound

/-- The linked caller enters SHA-256 Write on the duplicate, with
the actual handler state retained in the allocation witness. -/
private theorem NullHashEntry.writeOfBounds (h : NullHashEntry flags sig hash key array fresh s t)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (size : hash.length = 20) :
    ∃ x, KeyHash.VectorWriting sig hash [] key.data 0 (payload 1) array fresh x (Eq t) := by
  have start := h.inputs size
  obtain ⟨rfl, _, early⟩ := h.layoutOfBound bounds.2
  have space : Heap.Fresh (protect lockLive
      [(0, []), (payload 1, key.data), (fresh, key.data)] (headers 4) 4)
        permissions.readable permissions.writable 0 0 (SequencePool.reader 20) 20 :=
    SequencePool.reader_fresh access (belowReader early (by simp) (by decide))
      (by decide : 0 ≤ 520) (by decide) (by decide)
  have ready : Heap.Fresh (protect live
      [(0, []), (payload 1, key.data), (fresh, key.data)] (headers 4) 4)
        permissions.readable permissions.writable 0 0 (SequencePool.reader 20) 20 :=
    StackItems.restrictFresh space (fun _ held =>
      held.elim (fun older => .inl (StackItems.mono moreLive older)) .inr)
  obtain ⟨call, out, buffer⟩ := start.acquire (sig := sig) (start := Eq t) rfl ready
  obtain ⟨back, u, reached⟩ := buffer.beginVectorSha start size
  obtain ⟨v, ctor⟩ := reached.callSha start size
  exact ctor.write bounds.1

/-- The measured pop, allocation, transfer and release give the
three-slot stack with HASH160 on top. All writes are outside the
verifier's selector, saved vector and saved buffers. -/
private theorem NullHashEntry.publishOfBounds (h : NullHashEntry flags sig hash key array fresh s t)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out) :
    ∃ y, VectorStacked 0 (payload 1) array fresh [] key.data out y ∧
      readLE y.mem (sp + 8) 8 = readLE out.mem (sp + 8) 8 ∧
      KeepsRegion out.mem y.mem (sp + 80) 24 ∧ KeepsRegion out.mem y.mem Flagged.backup 3072 := by
  have history := h.history size done
  obtain ⟨b, allocated⟩ := done.result.allocateFrom history bounds.1 size (by decide)
    bounds.2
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

/-- Every reached digest return leads back to the locking loop
with the commitment still unread, for both branches of the selector. -/
private theorem NullHashEntry.resumeOfBounds (h : NullHashEntry flags sig hash key array fresh s t)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out)
    (bit : readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1)
    (pair : SavedNullPair flags out.mem key.data) :
    ∃ w, NullPublished flags hash key.data array fresh s t out w := by
  obtain ⟨y, run, flag, head, buffers⟩ := h.publishOfBounds bounds size done
  have frame : ReturnFrame s t s.regs y.mem := by
    refine ⟨rfl, ?_⟩
    intro a fit low gap
    exact (run.caller a fit low gap).trans (done.frame.caller a fit low gap)
  obtain ⟨_, exit⟩ := h.exit
  obtain ⟨w, next⟩ := run.advanceFrom (outer := ReturnFrame s t) (h.history size done)
    done.result done.control size done.loop h.lock.call.2.2.1 h.lock.call.2.2.2.1
    h.state exit h.active h.args.1 frame
  refine ⟨w, ⟨y, run, next⟩, ?_, ?_⟩
  · rw [next.2.2.1]
    exact flag.trans bit
  rw [next.2.2.1]
  exact pair.after bounds.2 head buffers

/-- The checked selector and backup survive the actual hash computation
for every response to the four byte-level method calls. -/
theorem NullHashEntry.digestOfBounds (h : NullHashEntry flags sig hash key array fresh s t)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (size : hash.length = 20) :
    NullDigestThrough flags sig hash key array fresh t (fun out =>
      ∃ w, NullPublished flags hash key.data array fresh s t out w) := by
  obtain ⟨x, first⟩ := h.writeOfBounds bounds size
  refine ⟨x, first, fun one => ?_⟩
  obtain ⟨z, fin⟩ := first.finalizing one
  refine ⟨z, fin, fun two => ?_⟩
  obtain ⟨v, ctor⟩ := fin.ripemd two
  obtain ⟨w, u, writing⟩ := ctor.write
  refine ⟨v, w, u, writing, fun three => ?_⟩
  obtain ⟨y, last⟩ := writing.finalizing three
  refine ⟨y, last, fun four => ?_⟩
  have done := h.returned last four
  obtain ⟨prior, keptHeader, keptStore⟩ := backupPreserved h.lock.call h.prior
  have bit := prior.trans h.lock.bit
  have pair := h.lock.backup.after bounds.2 keptHeader keptStore
  obtain ⟨flag, header, store⟩ := done.preserves
  have selected := flag.trans bit
  have saved := pair.after bounds.2 header store
  exact ⟨done, selected, saved, h.resumeOfBounds bounds size done selected saved⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
