import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifierReturn
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestWeight

/-!
  # The actual verifier Boolean and the saved witness condition

  The verifier has returned to the checker. Combine AL with
  the saved witness mask and cursors, leaving the actual outer
  interpreter return separate.

  Checked claims:
  * The mask, witness cursors and signing digest survive the verifier.
  * AL and the saved witness condition give the expected flagged verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.Legacy (image)
open Eval.PubKey
open VerifyWitness (sp)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y z : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8}

/-- Read the actual verifier Boolean in AL and apply the witness
condition using the checker's saved mask and the caller's cursors. -/
def verifierVerdict (z : State) : Bool :=
  let w := readLE z.mem (sp + 1952#64) 8
  let mask := (readLE z.mem (checkerSP + 184) 8).truncate 32
  (z.regs 0).truncate 8 == 1 && (mask &&& 2048 == 0 || readLE z.mem w 8 == readLE z.mem (w + 8) 8)

/-- The returned Boolean and witness condition give the expected
flagged verdict on the same digest and caller. -/
theorem MethodDigest.readVerifier
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (size : hash.length = 20) (result : VerifierResult y z (returnedTest y)) :
    verifierVerdict z = expectedDigestVerdict y := by
  have header : readLE y.mem (sp + 1952#64) 8 = Core.SequenceWitness.address :=
    (h.decision.frame h.changes _ _ (separate (by decide) (by decide) (by decide))).trans
      (h.decision.entry.witnessHeader size).1
  have code : ((z.regs 0).truncate 8 == 1) = returnedTest y := by
    rw [result.result]
    cases returnedTest y <;> rfl
  rw [verifierVerdict, expectedDigestVerdict]
  rw [code, result.frame (sp + 1952#64) 8 (separate (by decide) (by decide) (by decide)),
    header, result.frame (checkerSP + 184) 8 (separate (by decide) (by decide) (by decide)),
    result.frame Core.SequenceWitness.address 8 (separate (by decide) (by decide) (by decide)),
    result.frame (Core.SequenceWitness.address + 8) 8
      (separate (by decide) (by decide) (by decide))]

/-- The verifier returns the expected signature test and leaves
the saved caller and its independent signing digest intact. -/
structure MethodResult (flags : Script.Flags) (tx : Tx) (i : Nat)
    (hash signature key : List UInt8) (method : UInt8) (origin y z : State) : Prop where
  /-- The checker received the verifier's Boolean from this digest. -/
  result : VerifierResult y z (returnedTest y)
  /-- The original invocation's caller and backup remain live. -/
  caller : CheckCaller flags signature key origin z.mem
  /-- The mask still comes from the original input. -/
  saved : readLE z.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags
  /-- The preserved R12 addresses the actual independent signing digest. -/
  digest : ShaReply.argument z.mem (z.regs 12) 32 =
    (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes
  /-- The readback uses AL from the verifier and the original witness condition. -/
  verdict : verifierVerdict z = expectedDigestVerdict y

/-- Every linked verifier return preserves the original signing
digest, the saved caller and the witness-adjusted verdict. -/
theorem MethodDigest.verifierResult
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (size : hash.length = 20) (result : VerifierResult y z (returnedTest y)) :
    MethodResult flags tx i hash signature key method origin y z := by
  obtain ⟨caller, saved, digest⟩ := h.retained result.frame
  refine ⟨result, caller, saved, ?_, h.readVerifier size result⟩
  rw [result.kept.2.2.1]
  exact digest

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
