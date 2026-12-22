import BtcLean.Impl.ISA.RV64.VerifyBackupHashThrough

/-!
  # RV64 digest publication with a saved P2SH stack

  Core pops the duplicate, reuses its slot for the twenty-byte
  digest and releases the temporary. While the occupied array
  changes, the second array and its payloads stay live.

  Checked claims:
  * The actual growth path is sufficient for the shared replacement proof.
  * The three active elements are the signature, key and computed digest.
  * Publication preserves the selector, saved header and both saved buffers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)

open KeyHash (Stacked HandlerHistory poppedFrame clearedFrame reservedFrame)

/-- The actual flagged calls supply the growth and read history of
the common digest replacement proof. -/
theorem HashEntry.history (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out) :
    HandlerHistory sig hash signature.data key.data ptr address array fresh out := by
  obtain ⟨_, un, _⟩ := h.lock.path
  obtain ⟨_, _, _, pushed⟩ := un.path
  obtain ⟨w, dup, after⟩ := h.path
  obtain ⟨v, first, step⟩ := dup.path
  refine ⟨t, h.inputs size, done.loop, done.frame, ?_, s, v, w, headers 2,
    lockLive, moreLive, h.lock.keep, first, step, after⟩
  intro sa kb
  have bounds : ∀ b ∈ ([(ptr, signature.data), (address, key.data)] : Items).map Prod.snd,
      b.length ≤ 520 := by simp [sa, kb]
  exact (VerifySequencePool.pairLayout bounded pushed rfl bounds).2.1

/-- The measured pop, allocation, transfer and release give the
three-slot stack with HASH160 on top. All writes are outside the
verifier's selector, saved vector and saved buffers. -/
theorem HashEntry.publish (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out) :
    ∃ y, Stacked ptr address array fresh signature.data key.data out y ∧
      readLE y.mem (sp + 8) 8 = readLE out.mem (sp + 8) 8 ∧
      KeepsRegion out.mem y.mem (sp + 80) 24 ∧ KeepsRegion out.mem y.mem Flagged.backup 3072 := by
  have history := h.history size done
  obtain ⟨b, allocated⟩ := done.result.allocateFrom history size
    (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2
  have gap : DisjointRead Flagged.backup 3072 (payload 2) 20 := away (by decide)
  obtain ⟨u, copied, keep⟩ := allocated.copyFrom history size done.result gap
  obtain ⟨y, back⟩ := copied.releaseFrom history size done.result
  have run := copied.stacked back done.result
  refine ⟨y, run, run.read (kept (by decide)) (away (by decide)) (away (by decide)), ?_, ?_⟩
  · intro i k hi
    have header : Span live (sp + 80) 24 := kept (by decide)
    have endGap : DisjointRead (sp + 64) 8 (sp + 80) 24 := away (by decide)
    have vac : DisjointRead (headers 4 + 48) 24 (sp + 80) 24 := away (by decide)
    exact run.read (header.field i k hi) (endGap.field i k hi) (vac.field i k hi)
  intro i k hi
  have reserve := StackItems.regionSpan
    (KeyHash.retained ptr address array signature.data key.data)
    (by decide : Flagged.backup.toNat + 3072 ≤ 2 ^ 64)
  have endGap : DisjointRead (sp + 64) 8 Flagged.backup 3072 := away (by decide)
  have vac : DisjointRead (headers 4 + 48) 24 Flagged.backup 3072 := away (by decide)
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := allocated
  rw [back.read (endGap.field i k hi) (vac.field i k hi), keep.read (reserve.field i k hi),
    reservedFrame _ _ (vac.field i k hi), mem, clearedFrame _ _ (vac.field i k hi),
    poppedFrame _ _ (endGap.field i k hi)]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
