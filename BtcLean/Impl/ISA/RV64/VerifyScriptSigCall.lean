import BtcLean.Impl.ISA.RV64.VerifyScriptCodeCall
import BtcLean.Impl.ISA.RV64.VerifyVectorSignature

/-!
  # The RV64 Core CHECKSIG call for any script code

  EvalChecksig depends on its arguments, the two stack vectors and the
  linked image. The opcodes that led to the call are not part of its
  precondition.

  Checked claims:
  * SigCall states every fact the helper reads at entry.
  * VectorAtSigCall.toSigCall supplies it for the P2PKH interpreter path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Eval.Payload.Sequence (protect)
open Tokenizer (word)

variable {hash signature key : List UInt8} {ptr address array : Word} {s t : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The state of the caller when it enters the signature helper with a
nonempty signature and the given script code. -/
structure SigCall [room : StackRoom (BitVec 64)] (script signature key : List UInt8)
    (ptr address array bits : Word)
    (t : State) : Prop where
  /-- The script code is nonempty and within the interpreter's limit. -/
  size : 0 < script.length ∧ script.length ≤ 10000
  /-- The registers and the stacked arguments follow the linked ABI. -/
  args : CheckArgs array bits script.length t
  /-- The linked image and the locking script are loaded. -/
  image : ScriptImage script t.mem
  /-- The interpreter owns both input vectors. -/
  store : SignatureStore t.mem signature key ptr address array
  /-- The stack guard has its fixed value. -/
  guard : readLE t.mem 0x6028 8 = 0xc0ffee
  /-- The helper's own buffer is unused by the caller if it is needed. -/
  room : 28 < script.length → ∀ a k,
    Span (protect live [(ptr, signature), (address, key)] array room.slots) a k →
      DisjointRead codeBuffer script.length a k

/-- The operands stay live when the caller reserves further bytes. -/
theorem VectorAtSigCall.signatureStore {ctx : LoopFrame}
    (call : VectorAtSigCall hash signature key ptr address array s t ctx)
    (signed : 0 < signature.length) : SignatureStore t.mem signature key ptr address array := by
  have h := call.active.store
  have sub := ctx.sub
  refine ⟨⟨h.pos, h.fits, h.header, ?_, Core.StackItems.restrictFresh h.reader (fun _ gap =>
    gap.imp_left (Core.StackItems.mono sub))⟩, signed⟩
  obtain ⟨bytes, owned, slots⟩ := h.contents
  exact ⟨bytes, owned.restrict sub,
    Core.StackItems.restrictFresh slots (fun _ => Core.StackItems.mono sub)⟩

/-- The P2PKH handler reaches the helper with its 25-byte script code. -/
theorem VectorAtSigCall.toSigCall {ctx : LoopFrame}
    (call : VectorAtSigCall hash signature key ptr address array s t ctx)
    (signed : 0 < signature.length) (guard : readLE t.mem 0x6028 8 = 0xc0ffee)
    (size : hash.length = 20) :
    SigCall (keyHashScript hash) signature key ptr address array ctx.flags t := by
  have width : (keyHashScript hash).length = 25 := by simp [keyHashScript, size]
  refine ⟨by omega, ?_, call.active.image, call.signatureStore signed, guard, fun large => ?_⟩
  · rw [width]
    exact checkArgs call.args call.bind
  omega

variable [room : StackRoom (BitVec 64)]

/-- Writes confined to the helper frame and its buffer keep both operands. -/
theorem SigCall.storeAfter {script : List UInt8} {bits : Word} {heap : Memory}
    (call : SigCall script signature key ptr address array bits t)
    (frame : CodeFrame script.length 240 t.mem heap) :
    SignatureStore heap signature key ptr address array := by
  have gap : DisjointRead checkFrame 240 (sp + 56) 24 := away (by decide)
  refine call.store.after (fun i hi => frame _ _ (gap.field i 8 hi) fun large => ?_) ?_
  · apply away
    have buf : codeBuffer.toNat = 0x4700000 := rfl
    have low : (sp + 56).toNat + 24 ≤ 0x8000 := by decide
    have at' : (sp + 56 + word i).toNat = (sp + 56).toNat + i := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have small := call.size.2
    omega
  intro a k span sep
  exact frame _ _ (sep _ _ (VerifySequenceFixture.kept (by decide)))
    fun large => call.room large a k span

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
