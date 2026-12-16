import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyPost

/-!
  # The RV64 checker's memory after a digest return

  The caller must keep both local operands across SignatureHash. Use
  the two disjoint write regions to preserve the key array, shortened
  signature vector, processed script and interpreter stack.

  Checked claims:
  * The local signature vector retains its original start, end and capacity.
  * The checker retains both copies of the operands and the caller's frame.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {hash signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

open VerifySequencePool (respond move)
open VerifySequenceFixture (readable writable)
open Tokenizer (Keeps)

open Core.SequencePool (signatureBuffer reader)
open VerifySequenceFixture (kept live)
open VerifyWitness (sp)
open Eval.Payload.Sequence (Store)

/-- Each byte outside the two written regions retains its original value. -/
theorem HashWrites.byte (h : HashWrites m heap) {a : Word} {n j : Nat}
    (low : DisjointRead hashFrame 832 a n) (high : DisjointRead hashResult 32 a n)
    (lt : j < n) : heap (a + word j) = m (a + word j) := by
  have same := h _ _ (low.field j 1 (by omega)) (high.field j 1 (by omega))
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The local vector between the frame and the digest remains shortened
and its entire logical payload still contains the original prefix. -/
theorem HashWrites.shortened (h : HashWrites m heap)
    (fields : SignatureFields m signature.length (signatureBuffer + word signature.dropLast.length))
    (payload : Core.ScriptRange m signatureBuffer
      (signatureBuffer + word signature.dropLast.length) signature.dropLast)
    (bound : signature.length ≤ 520) :
    Core.Output.Holds heap (deleteFrame + 8) signatureBuffer
      (signatureBuffer + word signature.length) signature.dropLast := by
  have after : SignatureFields heap signature.length
      (signatureBuffer + word signature.dropLast.length) := by
    unfold HashWrites at h
    simpa (disch := exact away (by decide)) only [SignatureFields, h] using fields
  refine ⟨after, ?_⟩
  intro j hj
  rw [h.byte (n := 520) (away (by decide)) (away (by decide))
    (by rw [List.length_dropLast] at hj; omega), payload.contents j hj]

/-- The two original vectors, their ownership and the interpreter's stack
header survive the writes into the checker stack. -/
theorem HashWrites.store (h : HashWrites m heap)
    (old : Store permissions live m (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20) :
    Store permissions live heap (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20 := by
  have low : DisjointRead hashFrame 832 (sp + 56) 24 := away (by decide)
  have high : DisjointRead hashResult 32 (sp + 56) 24 := away (by decide)
  exact ⟨old.pos, old.fits, old.header.after fun j hj => h _ _
    (low.field j 8 hj) (high.field j 8 hj), old.afterReads fun _ _ _ sep =>
    h _ _ (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide))), old.reader⟩

/-- The two writable regions miss every byte of the static image. -/
theorem HashWrites.image [supplied : Core.CallerMemory (BitVec 64)]
    (h : HashWrites m heap) (old : ImageAt hash m) : ImageAt hash heap := by
  intro p inside
  have lo : hashFrame.toNat = 29008 := rfl
  have hi : hashResult.toNat = 29872 := rfl
  unfold staticByte at inside
  simpa [word] using (h.byte (a := p) (n := 1) (away (by omega))
    (away (by omega)) (by decide : 0 < 1)).trans (by simpa [word] using old p inside)

/-- The digest fits below the public key. The linkage, helper slots,
script and inputs all remain valid for the next checker instruction. -/
theorem HashWrites.checker [supplied : Core.CallerMemory (BitVec 64)]
    (h : HashWrites m heap) (old : CheckerMemory hash signature key ptr address array r q m)
    (size : hash.length = 20) (bound : key.length ≤ 65) :
    CheckerMemory hash signature key ptr address array r q heap := by
  have low : DisjointRead hashFrame 832 checkedKey 65 := away (by decide)
  have high : DisjointRead hashResult 32 checkedKey 65 := away (by decide)
  have limit : (Spend.keyHashCode hash signature).length ≤ 25 := by
    rw [Spend.keyHashCode_length size]
    split <;> decide
  have keep := h
  unfold HashWrites at keep
  refine ⟨?_, ⟨?_, (h _ _ (away (by decide)) (away (by decide))).trans old.inputs.guard,
    (h _ _ (away (by decide)) (away (by decide))).trans old.inputs.version,
    (h _ _ (away (by decide)) (away (by decide))).trans old.inputs.length,
    old.inputs.code.after ?_, h.store old.inputs.store, h.image old.inputs.image⟩,
    old.bytes.after fun _ lt => h.byte low high (lt.trans_le bound)⟩
  · simpa (disch := exact away (by decide)) only [CheckerSaved, keep] using old.saved
  · simpa (disch := exact away (by decide)) only [CheckSaved, keep] using old.inputs.saved
  exact fun _ lt => h.byte (away (by decide)) (away (by decide)) (lt.trans_le limit)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
