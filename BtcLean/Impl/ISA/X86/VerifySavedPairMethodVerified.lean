import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResult

/-!
  # The five service calls on one flagged verification path

  Keep the reached key service request and every subsequent
  choice of reply. One witness exposes the actual verification
  call, its input bytes and the return to the original checker.

  Checked claims:
  * Every service choice continues with the original caller and verifier result.
  * A single history witnesses the verification request, reply and checked return.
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
  {flags : Script.Flags} {origin target u t d r y k : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8}
  {next : State → Prop}

/-- Each call admits a reply. Every reply path from the selected
key request returns through the same checker and continues there. -/
structure ThroughVerifier (flags : Script.Flags) (tx : Tx) (i : Nat)
    (hash signature key left right : List UInt8) (method : UInt8)
    (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (origin y k : State) (next : State → Prop) : Prop where
  /-- The installed verifier called the key service. -/
  request : MethodKeyRequest flags tx i hash signature key method origin y k
  /-- Every key and compact response reaches the linked DER return. -/
  parser : PairChecked encode sig signature key left right y k
  /-- Every normalization and verification reply reaches the verifier return. -/
  check : AfterPair encode sig key left right y (returnedTest y)
  /-- The verification service reads the signing digest produced by this invocation. -/
  digest : ∀ {b out a c}, Normalized sig y b out a → VerifyRequest y a c →
    ShaReply.argument c.mem (c.regs 2) 32 =
      (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes
  /-- All returns preserve the original caller and lead to the same continuation. -/
  resume : ∀ z, VerifierResult y z (returnedTest y) →
    MethodResult flags tx i hash signature key method origin y z ∧ next z

/-- A parsed key and the two supported fields take the matching
request through every service reply to the caller's continuation. -/
theorem MethodDigest.throughVerifier
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (request : MethodKeyRequest flags tx i hash signature key method origin y k)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key)
    (parsed : Spend.keyParses key = true)
    (pair : Pair32 signature.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (rep : Faithful encode sig)
    (resume : ∀ z, MethodResult flags tx i hash signature key method origin y z → next z) :
    ThroughVerifier flags tx i hash signature key left right method encode sig origin y k next := by
  refine ⟨request, h.parsePair request size parsed pair first second lo hi rep,
    h.afterPair rep size shape pair, fun norm call => h.verifyBytes norm call, ?_⟩
  intro z done
  have result := h.verifierResult size done
  exact ⟨result, resume z result⟩

/-- One complete reply history witnesses both the digest at the
actual verification call and the checker state after the linked RET. -/
theorem ThroughVerifier.reached
    (h : ThroughVerifier flags tx i hash signature key left right method encode sig
      origin y k next) :
    ∃ z b out a c response,
      VerifiedTrace encode sig signature key left right y k z (returnedTest y) ∧
      Normalized sig y b out a ∧ VerifyRequest y a c ∧ VerifyReply encode sig c response ∧
      Returns permissions response (· = z) ∧
      ShaReply.argument c.mem (c.regs 2) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes ∧
      MethodResult flags tx i hash signature key method origin y z ∧ next z := by
  obtain ⟨z, trace⟩ := h.parser.verified h.check
  obtain ⟨b, _, _, _, _, _, out, _, a, c, response, _, _, _, _, _, _, _, _, _, _, _,
    norm, call, reply, returned⟩ := trace.2
  exact ⟨z, b, out, a, c, response, trace, norm, call, reply, returned, h.digest norm call,
    h.resume z trace.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
