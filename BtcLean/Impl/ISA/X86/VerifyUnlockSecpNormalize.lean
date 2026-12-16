import BtcLean.Impl.ISA.X86.VerifyUnlockSecpResume
import BtcLean.Impl.ISA.X86.EvalPubKeyNormalize

/-!
  # Calling the x86-64 normalization service in place

  The signature is both the source and the destination. The adjacent
  public key and the verifier's saved return address are separate.

  Checked claims:
  * The in-place call uses the exact 64-byte object returned by DER.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {deep : Bool}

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


/-- The verifier asks the normalization service to update its signature
object in place. The key and call link are outside this writable span. -/
def NormalizeRequest (y a s : State) : Prop :=
  SecpCall y a s coreAMD64SecpSignatureNormalizeBase 187 coreAMD64SecpSignatureNormalize ∧
  s.regs 2 = s.regs 6 ∧ UserSpan permissions.writable (s.regs 6) 64 ∧
  DisjointRead (s.regs 6) 64 verifySP 64 ∧ DisjointRead (s.regs 6) 64 (s.regs 4) 8

/-- A successful linked DER return reaches the in-place normalization
call with the original verifier's saved registers and thread intact. -/
theorem ParsedDer.normalize [supplied : Core.CallerMemory (BitVec 64)]
    (h : ParsedDer sig left right y b e u out)
    (source : Source hash y.mem deep)
    (size : hash.length = 20) :
    ∃ s, NormalizeRequest y out s := by
  have images := (source.afterVerifier h.test.frame).parsers size
  have result : (out.regs 0).truncate 32 = 1 := by rw [h.result]; rfl
  have write : UserSpan permissions.writable (out.regs 4 - 8) 8 := by
    rw [h.test.stack]
    exact writable (by decide) (by decide)
  obtain ⟨_, s, path, pc, fs, mem, top, ctx, dest, input, bx, bp, key, high, next, last⟩ :=
    callNormalize (f := out.flags) (fs := out.fsBase) images.verify.1 images.verify.2
      result write images.slot.2 images.slot.1
  rw [← h.test.pc] at path
  have call := h.test.secpCall source size (fun after => (after.crypto size).1)
    (by decide : (coreAMD64PubKeyVerifyBase + 187).toNat < 2 ^ 47) path pc fs mem top ctx
    (dest.trans h.args.1) (bx.trans h.args.1) (bp.trans h.args.2.1) (key.trans h.args.2.2)
    high next last
  refine ⟨s, call, input.trans dest.symm, ?_⟩
  rw [call.object.1, call.link.1]
  exact ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- RDX names the object in the verifier's second local before the call. -/
theorem NormalizeRequest.input (h : NormalizeRequest y a s) :
    ShaReply.argument s.mem (s.regs 2) 64 = ShaReply.argument a.mem (verifySP + 64) 64 := by
  rw [h.2.1]
  exact h.1.objects.2

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
