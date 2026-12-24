import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthReads

/-!
  # Retaining both original items through growth

  The fresh region is disjoint from each vector regardless of whether
  the two byte strings have the same content or length.

  Checked claims:
  * The new allocation cannot overlap the original signature.
  * Both payloads, the header array and reader survive every growth write.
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
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (reader signatureBuffer)
open VerifySequenceFixture (live kept)
open VerifyWitness (sp)
open Eval.Payload.Sequence (Store)

variable {cap total : Nat} {keep : Word → Prop} {out : Memory}

variable [room : StackRoom (BitVec 64)]

/-- Every request that reserves space outside the retained regions
is disjoint from the entire original signature. -/
theorem bufferSeparate
    (fresh : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer cap)
    (store : SignatureStore m signature key ptr address array) :
    DisjointRead signatureBuffer cap ptr signature.length := by
  have span := store.contents.2.1.span (ptr := ptr) (bytes := signature) (by simp)
  exact fresh.apart (span.mono fun _ hx => .inl (Core.StackItems.mono (fun _ h => .inl h) hx))

/-- Growth preserves the ownership and bytes of the stack, including
both payloads in the dynamic part of the live set. -/
theorem GrowthReads.store (h : GrowthReads cap m heap) (small : cap ≤ 784)
    (fresh : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer cap)
    (old : SignatureStore m signature key ptr address array) :
    SignatureStore heap signature key ptr address array := by
  have low : DisjointRead insertFrame 64 (sp + 56) 24 := away (by decide)
  have high : DisjointRead pushObject 32 (sp + 56) 24 := away (by decide)
  have buf : DisjointRead signatureBuffer cap (sp + 56) 24 := bufferGap small (by decide)
  refine old.after (fun i hi => h _ _
    (low.field i 8 hi) (high.field i 8 hi) (buf.field i 8 hi)) ?_
  intro p k span sep
  apply h p k (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide)))
  exact fresh.apart (span.mono fun _ hx => hx.imp_left (Core.StackItems.mono (fun _ v => .inl v)))

omit room in
/-- The saved interpreter words and both length fields survive the
nested call and every copy into the fresh buffer. -/
theorem GrowthReads.caller (h : GrowthReads cap m heap) (small : cap ≤ 784)
    (saved : CheckSaved r m) : CheckSaved r heap := by
  unfold GrowthReads at h
  simpa (disch := first | exact bufferGap small (by decide) | exact away (by decide))
    only [CheckSaved, h] using saved

omit room in
/-- The first CScript keeps the entire script code after any signature
is stored in the allocated buffer. -/
theorem GrowthReads.code (h : GrowthReads cap m heap) (small : cap ≤ 784)
    (src : StoredCode script m) : StoredCode script heap := by
  have low : DisjointRead insertFrame 64 codeObject 32 := away (by decide)
  have high : DisjointRead pushObject 32 codeObject 32 := away (by decide)
  have buf : DisjointRead signatureBuffer cap codeObject 32 := bufferGap small (by decide)
  have below : DisjointRead insertFrame 64 codeBuffer 10000 := away (by decide)
  have above : DisjointRead pushObject 32 codeBuffer 10000 := away (by decide)
  have base : signatureBuffer.toNat = 0x4600000 := rfl
  have next : codeBuffer.toNat = 0x4700000 := rfl
  have apart : DisjointRead signatureBuffer cap codeBuffer 10000 := away (by omega)
  have bound := src.bound
  exact src.after ⟨h _ _ (away (by decide)) (away (by decide)) (bufferGap small (by decide)),
    fun i k fit => h _ _ (low.field i k fit) (high.field i k fit) (buf.field i k fit),
    fun _ i hi => h _ _ (below.field i 1 (by omega)) (above.field i 1 (by omega))
      (apart.field i 1 (by omega))⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
