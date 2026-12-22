import BtcLean.Impl.ISA.X86.VerifySavedPairMethodParsedPair
import BtcLean.Impl.ISA.X86.VerifyUnlockSecpVerify

/-!
  # The verifier receives the digest from this input

  Start at normalization's actual return. Follow the checked
  call to the installed verifier with the original digest pointer
  and its 32 bytes.

  Checked claims:
  * Each normalization result yields an executable verification request.
  * The request reads the linked digest of the original input.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.Legacy (image)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y b out a s : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8}

/-- The caller enters verification with the original digest pointer
after every valid normalization response, regardless of its status. -/
theorem MethodDigest.verify
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (norm : Normalized sig y b out a) (size : hash.length = 20) :
    ∃ s, VerifyRequest y a s := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, result, _, _, addr, _⟩ := h.checker
  have images := (h.memory.source.afterVerifier norm.test.frame).parsers size
  have write : UserSpan permissions.writable (a.regs 4 - 8) 8 := by
    rw [norm.test.stack]
    exact writable (by decide) (by decide)
  obtain ⟨_, s, path, pc, fs, mem, top, ctx, obj, digest, pk, bx, bp, pub, high, next, last⟩ :=
    callVerify (f := a.flags) (fs := a.fsBase) images.verify.1 images.verify.2
      write images.slot.2 images.slot.1
  rw [← norm.test.pc] at path
  have call := norm.test.secpCall h.memory.source size (fun after => (after.crypto size).2)
    (by decide : (coreAMD64PubKeyVerifyBase + 208).toNat < 2 ^ 47) path pc fs mem top ctx
    (obj.trans norm.args.1) (bx.trans norm.args.1) (bp.trans norm.args.2.1)
    (pub.trans norm.args.2.2)
    high next last
  have keySlot := pk.trans norm.args.2.2
  have digestSlot := digest.trans (norm.args.2.1.trans addr)
  refine ⟨s, call, keySlot, digestSlot.trans result.symm, result, ?_⟩
  rw [keySlot, digestSlot]
  exact ⟨readable (by decide), readable (by decide)⟩

/-- At every associated verification request, the actual RDX buffer
contains the digest of the original input and final signature byte. -/
theorem MethodDigest.verifyBytes
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (norm : Normalized sig y b out a) (call : VerifyRequest y a s) :
    ShaReply.argument s.mem (s.regs 2) 32 =
      (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes :=
  (call.inputs norm).2.2.trans h.digest

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
