import BtcLean.Impl.ISA.RV64.VerifyKeyHashExternalPayload

/-!
  # The allocated signature object at return

  The stored length includes the bias while the script view does not.
  The pointer and capacity stay intact through the final byte copy.

  Checked claims:
  * The builder publishes the entire canonical push in an allocated prevector.
  * Its capacity is still the exact number of bytes requested at growth.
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

/-- The count includes the header, the payload and one storage bias.
The new script still owns its original allocation and capacity. -/
theorem ExternalPayload.object (h : ExternalPayload r ptr (Spend.signatureHeader signature).length
    signature.length w x y)
    (base : readLE w.mem pushObject 8 = signatureBuffer)
    (capacity : readLE w.mem (pushObject + 8) 4 = word cap)
    (bound : signature.length ≤ 520) :
    Core.Storage y.mem pushObject signatureBuffer (Script.pushEncoding signature).length ∧
      readLE y.mem (pushObject + 8) 4 = word cap := by
  have few := (headerWidth bound).2
  have gap : DisjointRead signatureBuffer 784 pushObject 32 := away (by decide)
  have apart := gap.storeField (Spend.signatureHeader signature).length signature.length
    (by omega)
  have ptrGap : DisjointRead (pushObject + 28) 4 pushObject 8 := away (by decide)
  have capGap : DisjointRead (pushObject + 28) 4 (pushObject + 8) 4 := away (by decide)
  obtain ⟨ready, written⟩ := h
  refine ⟨.inr ⟨?_, ?_⟩, ?_⟩
  · rw [written.count (apart.field 28 4 (by decide)) (by omega),
      Spend.signaturePush bound, List.length_append]
    congr 1
    omega
  · rw [written.same ptrGap (by simpa using apart.field 0 8 (by decide)), ready.mem, base]
  rw [written.same capGap (apart.field 8 4 (by decide)), ready.mem, capacity]

/-- The count write leaves both source ranges intact. The following
loop appends exactly the original signature to its relocated header. -/
theorem ExternalPayload.script (h : ExternalPayload r ptr (Spend.signatureHeader signature).length
    signature.length w x y)
    (head : Core.ScriptRange w.mem signatureBuffer
      (signatureBuffer + word (Spend.signatureHeader signature).length)
      (Spend.signatureHeader signature))
    (src : PayloadInput w.mem ptr signature) (bound : signature.length ≤ 520) :
    Core.ScriptRange y.mem signatureBuffer
      (signatureBuffer + word (Script.pushEncoding signature).length)
      (Script.pushEncoding signature) := by
  have few := (headerWidth bound).2
  have limit := Spend.signatureTotal bound
  obtain ⟨ready, written⟩ := h
  apply written.range bound rfl
  · rw [ready.mem]
    exact head
  · rw [ready.mem]
    exact src.source
  · exact (bufferGap (by omega) (by decide)).flip
  · exact src.apart _ _ (kept (by decide))
  rw [show signatureBuffer.toNat = 0x4600000 from rfl]
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
