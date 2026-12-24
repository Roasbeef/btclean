import BtcLean.Impl.ISA.RV64.VerifyScriptAtDigest
import BtcLean.Impl.ISA.RV64.VerifyScriptHashCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterHash
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterResumed

/-!
  # The checker after the legacy hash, for any script code

  The routine receives the script code after FindAndDelete, inline or
  in either of the two buffers. It returns the digest into the
  checker's frame and changes no input of the later verification.

  Checked claims:
  * The checker's call satisfies the entry conditions of the signing routine.
  * Every return with a digest leaves the inputs of the verifier.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (permissions respond move)
open VerifySequenceFixture (access executable imageIndex kept)
open VerifyWitness (away sp allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash
open KeyHash.Bip66 (argument)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)
open KeyHash.LegacyWriter

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The checker calls the signing routine on its stored script code. -/
theorem AtDigest.hashCall (h : AtDigest script code signature key buffer ptr address array r
    method s t) (pos : 0 < code.length) (tokens : Spend.SeparatorFree code 0) :
    HashCall method script code (heldData buffer code.length) t := by
  have inputs := h.memory.inputs
  have limit := inputs.bound
  refine ⟨h.pc, h.args, inputs.size, pos, tokens, h.args.2.2.2.1, inputs.image, inputs.guard,
    ⟨?_, inputs.count, ?_⟩, ?_⟩
  · unfold heldData
    split
    · exact .inl ⟨‹_›, rfl⟩
    refine .inr ⟨by omega, limit, ?_⟩
    rcases inputs.place with eq | eq <;> subst eq
    · have : codeBuffer.toNat = 0x4700000 := rfl
      omega
    have : resultBuffer.toNat = 0x4800000 := rfl
    omega
  · intro long
    rw [heldData, ite_eq_right (by omega)]
    exact inputs.pointer long
  rw [scriptAt, scriptAt, show word 0 = 0#64 from rfl, BitVec.add_zero]
  exact inputs.bytes

/-- The digest is in place and the verifier can start. -/
structure Digested (script code signature key : List UInt8) (buffer ptr address array : Word)
    (r : Nat → Word) (digest : Hash256) (s t : State) : Prop where
  /-- The checker has its operands and the digest. -/
  after : AfterHash script signature key s.regs digest t
  /-- The helper's inputs and the saved registers are intact. -/
  memory : CheckerInputs 0 script code signature key buffer ptr address array r s.regs t.mem
  /-- The writes stay in the checker's frame and the allocation. -/
  confined : Local s.mem t.mem

omit supplied room in
/-- The hash routine writes below its caller's locals and into the result. -/
theorem hashFramed (h : ResultWrites m heap) : Framed m heap 0x7000 1232 := by
  intro a k gap
  exact h _ _ (gap.storeField 0 1168 (by decide)) (gap.storeField 1200 32 (by decide))

/-- A return of the routine leaves the shortened signature, the key copy
and all inputs of the helper. -/
theorem AtDigest.resume (h : AtDigest script code signature key buffer ptr address array r
    method s t) (post : MessagePost t u digest) (bound : signature.length ≤ 520)
    (keyBound : key.length ≤ 65) :
    Digested script code signature key buffer ptr address array r digest s u := by
  obtain ⟨_, top, gp, tp, checker, vec, _, scr, cell, dst, pub, _, a, b, c, d⟩ := post.restored
  obtain ⟨old, ptrEq, vecEq, scriptEq, resultEq, keyEq⟩ := h.live
  have frame := hashFramed post.frame
  have saved : CheckerSaved s.regs u.mem := by
    have prior := h.memory.saved
    unfold Framed at frame
    simpa (disch := exact away (by decide)) only [CheckerSaved, frame] using prior
  have copy : Core.ScriptRange u.mem checkedKey (checkedKey + word key.length) key := by
    have gap : DisjointRead 0x7000 1232 checkedKey 65 := away (by decide)
    exact h.memory.bytes.after fun _ hi => frame.byte gap (hi.trans_le keyBound)
  have inputs := h.memory.inputs.after frame (.inr (by decide))
  have localVec := vec.trans vecEq
  refine ⟨⟨post.pc, ?_, saved, inputs.image, inputs.guard, copy,
    ⟨checker.trans ptrEq, localVec, scr.trans scriptEq, dst.trans resultEq, pub.trans keyEq⟩,
    ?_, post.result, post.digest⟩, ⟨saved, inputs, copy⟩,
    h.confined.trans fun p k low _ => frame p k (low.storeField 0 1232 (by decide))⟩
  · rw [CheckerLive, top, cell, gp, tp, a, b, c, d]
    exact old
  rw [localVec]
  have fields : SignatureFields u.mem signature.length
      (signatureBuffer + word signature.dropLast.length) := by
    have prior := h.fields
    have writes := post.frame
    unfold ResultWrites at writes
    simpa (disch := exact away (by decide)) only [SignatureFields, writes] using prior
  refine ⟨fields, ?_⟩
  have gap : DisjointRead 0x7000 1232 signatureBuffer 520 := away (by decide)
  intro j hj
  exact (frame.byte gap (by rw [List.length_dropLast] at hj; omega)).trans
    (h.payload.contents j hj)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
