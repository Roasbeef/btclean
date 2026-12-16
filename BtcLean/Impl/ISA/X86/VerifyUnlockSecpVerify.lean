import BtcLean.Impl.ISA.X86.VerifyUnlockSecpNormalized
import BtcLean.Impl.ISA.X86.EvalPubKeyVerify

/-!
  # The x86-64 ECDSA call uses the returned legacy digest

  The verifier consumes the normalized signature, the key returned
  by the SEC1 service and the 32 bytes originally written into the
  checker frame. It does not branch on the normalization status.

  Checked claims:
  * All three input spans are readable at the verification call.
  * The actual digest and public key come from the preceding returns.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out z a c d : State} {code : Nat} {output : List UInt8}


variable {tx : Tx} {i : Nat} {coin : Coin} {ptr address array : Word}
  {method : UInt8} {v first entry choice : State}

/-- The verification request carries the three object pointers in
RSI, RDX and RCX. Its digest address is the exact SignatureHash result. -/
def VerifyRequest (y a s : State) : Prop :=
  SecpCall y a s coreAMD64SecpVerifyBase 208 coreAMD64SecpVerify ∧
  s.regs 1 = verifySP ∧ s.regs 2 = y.regs 0 ∧ y.regs 0 = checkerSP + 48 ∧
  UserSpan permissions.readable (s.regs 1) 64 ∧ UserSpan permissions.readable (s.regs 2) 32

/-- The caller enters verification with the original digest pointer
after every valid normalization response, regardless of its status. -/
theorem Normalized.verify (h : Normalized sig y b out t)
    (route : LegacyHashReturn tx i coin hash signature key ptr address array method
      v first entry choice y epilogue) (size : hash.length = 20) :
    ∃ s, VerifyRequest y t s := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, result, _, _, addr, _⟩ := route.checker
  have images := (route.memory.source.afterVerifier h.test.frame).parsers size
  have write : UserSpan permissions.writable (t.regs 4 - 8) 8 := by
    rw [h.test.stack]
    exact writable (by decide) (by decide)
  obtain ⟨_, s, path, pc, fs, mem, top, ctx, obj, digest, pk, bx, bp, pub, high, next, last⟩ :=
    callVerify (f := t.flags) (fs := t.fsBase) images.verify.1 images.verify.2
      write images.slot.2 images.slot.1
  rw [← h.test.pc] at path
  have call := h.test.secpCall route.memory.source size (fun after => (after.crypto size).2)
    (by decide : (coreAMD64PubKeyVerifyBase + 208).toNat < 2 ^ 47) path pc fs mem top ctx
    (obj.trans h.args.1) (bx.trans h.args.1) (bp.trans h.args.2.1) (pub.trans h.args.2.2)
    high next last
  have keySlot := pk.trans h.args.2.2
  have digestSlot := digest.trans (h.args.2.1.trans addr)
  refine ⟨s, call, keySlot, digestSlot.trans result.symm, result, ?_⟩
  rw [keySlot, digestSlot]
  exact ⟨readable (by decide), readable (by decide)⟩

/-- The key, normalized signature and message are the bytes returned
by the earlier services and the original linked hash routine. -/
theorem VerifyRequest.inputs (call : VerifyRequest y t s) (h : Normalized sig y b out t) :
    ShaReply.argument s.mem (s.regs 1) 64 = ShaReply.argument b.mem verifySP 64 ∧
    ShaReply.argument s.mem (s.regs 6) 64 = ShaReply.argument t.mem (verifySP + 64) 64 ∧
    ShaReply.argument s.mem (s.regs 2) 32 = ShaReply.argument y.mem (y.regs 0) 32 := by
  rw [call.2.1, call.2.2.1, call.2.2.2.1]
  refine ⟨call.1.objects.1.trans h.publicKey, call.1.objects.2, sameArgument fun _ hi => ?_⟩
  exact call.1.frame.byte (separate (by decide) (by decide) (by decide)) hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
