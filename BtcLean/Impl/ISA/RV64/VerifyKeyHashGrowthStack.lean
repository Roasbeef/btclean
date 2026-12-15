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
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (reader signatureBuffer)
open VerifySequenceFixture (live kept)
open VerifyWitness (sp)
open Eval.Payload.Sequence (Store)

variable {cap total : Nat} {keep : Word → Prop} {out : Memory}

/-- Every request that reserves space outside the retained regions
is disjoint from the entire original signature. -/
theorem bufferSeparate
    (fresh : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer cap)
    (store : Store permissions live m (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20) : DisjointRead signatureBuffer cap ptr signature.length := by
  have span := store.contents.2.1.span (ptr := ptr) (bytes := signature) (by simp)
  exact fresh.apart (span.mono fun _ hx => .inl (Core.StackItems.mono (fun _ h => .inl h) hx))

/-- Growth preserves the ownership and bytes of the stack, including
both payloads in the dynamic part of the live set. -/
theorem GrowthReads.store (h : GrowthReads cap m heap) (small : cap ≤ 784)
    (fresh : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer cap)
    (old : Store permissions live m (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20) :
    Store permissions live heap (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20 := by
  have low : DisjointRead insertFrame 64 (sp + 56) 24 := away (by decide)
  have high : DisjointRead pushObject 32 (sp + 56) 24 := away (by decide)
  have buf : DisjointRead signatureBuffer cap (sp + 56) 24 := bufferGap small (by decide)
  refine ⟨old.pos, old.fits, old.header.after fun i hi => h _ _
    (low.field i 8 hi) (high.field i 8 hi) (buf.field i 8 hi), old.afterReads ?_, old.reader⟩
  intro p k span sep
  apply h p k (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide)))
  exact fresh.apart (span.mono fun _ hx => hx.imp_left (Core.StackItems.mono (fun _ v => .inl v)))

/-- The saved interpreter words and both length fields survive the
nested call and every copy into the fresh buffer. -/
theorem GrowthReads.caller (h : GrowthReads cap m heap) (small : cap ≤ 784)
    (saved : CheckSaved r m) (lens : CheckLengths m) :
    CheckSaved r heap ∧ CheckLengths heap := by
  unfold GrowthReads at h
  simpa (disch := first | exact bufferGap small (by decide) | exact away (by decide))
    only [CheckSaved, CheckLengths, h] using And.intro saved lens

/-- The 25 bytes in the first script are still the original locking
program after any signature stored in the allocated buffer. -/
theorem GrowthReads.locking (h : GrowthReads cap m heap) (small : cap ≤ 784)
    (src : Core.ScriptRange m (checkFrame + 56) (checkFrame + 81)
      (118 :: 169 :: 20 :: (hash ++ [136, 172]))) :
    Core.ScriptRange heap (checkFrame + 56) (checkFrame + 81)
      (118 :: 169 :: 20 :: (hash ++ [136, 172])) := by
  apply src.after
  intro i hi
  have lt : i < 25 :=
    hi.trans_eq (Nat.add_left_cancel (src.span.symm.trans (by decide)))
  have low : DisjointRead insertFrame 64 (checkFrame + 56) 25 := away (by decide)
  have high : DisjointRead pushObject 32 (checkFrame + 56) 25 := away (by decide)
  have buf : DisjointRead signatureBuffer cap (checkFrame + 56) 25 := bufferGap small (by decide)
  have eq := h _ _ (low.field i 1 lt) (high.field i 1 lt) (buf.field i 1 lt)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
