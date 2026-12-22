import BtcLean.Impl.ISA.X86.EngineWitnessFlagDigest
import BtcLean.Impl.ISA.Spend.KeyHashPushes

/-!
  # The hash routine reads the selected key on x86-64

  Checked claims:
  * The measured hash dispatch preserves its selected key and the first stack slot,
    including an empty signature.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate prior priorSpan)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s t v : State}

/-- The measured hash dispatch preserves its selected key
and the first stack slot, including an empty signature. -/
theorem Dispatched.digestForPushes
    (path : Dispatched m sig hash signature key s t v)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : KeyHashPushes sig [signature, key]) :
    ∃ w y, EnteredHash m sig hash signature key s t v w y := by
  obtain ⟨w, req, head⟩ := path.request ok
  obtain ⟨y, call⟩ := path.invokeHash req ok
  have before := AtRequest.keeps req path.kept
  have kept := call.preserved before
  have images := DigestLayout.hashesIn ok
  have small := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses small
  have first := AtRequest.item req src small path.kept path.signatureItem (by decide)
  have second := AtRequest.item req src small path.kept path.keyItem (by decide)
  have same : ∀ a n, FixedRead a n → readLE y.mem a n = readLE v.mem a n := by
    intro a n read
    have protectedRead : RV64.Span (prior 4) a n :=
      read.held (priorSpan (by decide)) (priorSpan (by decide))
    have frame := read.apart frameApart (separate (by decide) (by decide) (by decide))
    exact (call.keep protectedRead frame).trans (req.keep frame read.dup.2.2.2.2.2.1)
  refine ⟨w, y, path, req, (DigestLayout.setupIn ok).allocator.after before, call, ?_,
    fun a n read => (same a n (.inl read)).trans (path.fixed a n read),
    (same _ _ (.inr ⟨rfl, rfl⟩)).trans path.reset⟩
  obtain ⟨_, _, _, _, fields, _, dest⟩ := path.call
  refine ⟨kept, images.1.after kept, images.2.after kept,
    (call.engine 376 8 (by decide)).trans ?_, (call.engine 160 8 (by decide)).trans ?_,
    ⟨(call.engine 288 8 (by decide)).trans head.1,
      (call.engine 296 8 (by decide)).trans head.2.1,
      (call.engine 304 8 (by decide)).trans head.2.2⟩,
    call.item src small before first (by decide),
    call.item src small before second (by decide), ?_⟩
  · exact (req.keep (frameApart.field 376 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 376) (by decide))).trans
        ((dest.engine 376 8 (by decide)).trans fields.charged)
  · exact (req.keep (frameApart.field 160 8 (by decide))
      (DisjointRead.atOffsets (window 0) (dst := 296) (src := 160) (by decide))).trans
        ((dest.engine 160 8 (by decide)).trans fields.position)
  intro j hj
  have gap : DisjointRead hashFrame 448 (window 4) 20 :=
    separate (by decide) (by decide) (by decide)
  exact (call.writes.byte gap hj).trans (zeroDigest_at w.mem j hj)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
