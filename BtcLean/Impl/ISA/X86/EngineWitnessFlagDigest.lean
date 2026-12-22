import BtcLean.Impl.ISA.X86.EngineWitnessFlagInvoke

/-!
  # The selected key at the x86-64 Hash160 entry with consensus flags

  The handler has removed the duplicate. The two original slots
  refer into the same scriptSig even after the result allocation
  and the new link pushed by CALL.

  Checked claims:
  * The hash dispatch keeps the nil signature and original key.
  * The typed allocation and checked handler reach Hash160 on the key.
  * Both live items, the zeroed result and the fixed fields survive.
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

/-- The flagged path follows one pop, a descriptor-checked allocation
and the linked handler's call to Hash160 on the selected key. -/
structure EnteredHash (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s t v w y : State) : Prop where
  /-- The first two locking opcodes dispatch the hash handler. -/
  dispatch : Dispatched m sig hash signature key s t v
  /-- The handler saves the duplicate and requests an allocation. -/
  request : AtRequest sig signature key v w
  /-- The reached allocator is the linked newobject symbol. -/
  allocator : Loaded live old w.mem btcdAMD64NewObjectBase btcdAMD64NewObject
    (UserSpan permissions.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
  /-- The deterministic reply and the handler's checked instructions reach Hash160. -/
  call : DigestCall sig signature key w y
  /-- The engine, result area and both original items remain available. -/
  data : HashLive m y.mem sig signature key
  /-- The engine retains its original configuration. -/
  fixed : LockFields (window 0) (window 1) s.mem y.mem
  /-- The script switch's reset code separator survives. -/
  reset : readLE y.mem (window 0 + 168) 8 = 0

/-- The measured hash dispatch preserves its selected key
and the first stack slot, including a nil signature. -/
theorem Dispatched.digestInitial
    (path : Dispatched m sig hash signature key s t v)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) :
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

/-- The linked handler obtains a fresh result object and passes the
selected key to Hash160 while retaining both original scriptSig items. -/
theorem Dispatched.digest (path : Dispatched m sig hash signature key s t v)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) :
    ∃ w y, EnteredHash m sig hash signature key s t v w y := by
  exact Dispatched.digestInitial path ok (.inl seq)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
