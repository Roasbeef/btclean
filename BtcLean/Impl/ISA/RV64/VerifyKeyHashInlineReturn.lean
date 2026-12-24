import BtcLean.Impl.ISA.RV64.VerifyKeyHashAtPush

/-!
  # The returned inline RV64 signature script

  Each signature through 27 bytes occupies a direct header and its
  original payload, including the hash type at the end.

  Checked claims:
  * The returned script matches the independent push for all inline lengths.
  * The original locking script, helper frame and input stack survive.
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

open VerifySequenceFixture (kept)

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- At the linked return the inline object encodes precisely the
original signature and the helper still has its entire locking script. -/
theorem InlinePayload.returned {ctx : LoopFrame}
    (h : InlinePayload b.regs ptr signature.length v w)
    (built : AtBuilder script signature key ptr address array t b ctx)
    (head : AtHeader script signature array b y u)
    (branch : AtCapacity signature ptr b u v) (short : signature.length ≤ 27) :
    AtPush script signature key ptr address array pushObject t b w := by
  have bound : signature.length ≤ 520 := by omega
  have width : (Spend.signatureHeader signature).length = 1 := by
    rw [Spend.signatureHeader_length bound, ite_eq_left (by omega)]
  have total : (Script.pushEncoding signature).length = 1 + signature.length := by
    rw [Spend.signaturePush bound, List.length_append, width]
  have frame := h.frame short
  have image := h.image (head.image.trace branch.trace)
  have reads : BuilderReads b.mem w.mem :=
    head.reads.trans fun a k _ gap => (frame _ _ gap).trans (by rw [branch.mem])
  obtain ⟨back, ready, written⟩ := h
  have same := ready.mem.trans branch.mem
  have input := payloadInput (head.reads.store built.store) bound
  refine ⟨written.back.1.trans built.call.2, written.back.2, ?_, ?_,
    reads.code built.code, reads.saved built.saved,
    reads.store built.store, image⟩
  · have room : DisjointRead (pushObject + 1) 27 (pushObject + 28) 4 := away (by decide)
    have enough : DisjointRead (pushObject + 1) signature.length (pushObject + 28) 4 := by
      simpa using room.storeField 0 signature.length (by omega)
    rw [total]
    exact .inl ⟨written.count enough (by omega), by omega, rfl⟩
  apply written.range bound
  · rw [width]
    rfl
  · rw [same]
    exact head.inlineBytes.2
  · rw [same]
    exact input.source
  · rw [width]
    exact away (by decide)
  · exact input.apart _ _ (kept (by decide))
  rw [total, show pushObject.toNat = 30152 from rfl]
  omega

/-- Every signature up through the inline limit returns from the
builder at the original helper with a checked canonical push. -/
theorem AtCapacity.inlineReturn {ctx : LoopFrame}
    (h : AtCapacity signature ptr b u v)
    (built : AtBuilder script signature key ptr address array t b ctx)
    (entered : AtInsert signature array b z)
    (head : AtHeader script signature array b y u)
    (size : script.length ≤ 10000) (short : signature.length ≤ 27) :
    ∃ w, InlinePayload b.regs ptr signature.length v w ∧
      AtPush script signature key ptr address array pushObject t b w := by
  obtain ⟨w, path⟩ := h.writeInline built entered head size short
  exact ⟨w, path, path.returned built head h short⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
