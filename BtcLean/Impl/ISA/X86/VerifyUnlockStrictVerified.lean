import BtcLean.Impl.ISA.X86.VerifyUnlockStrictTrace
import BtcLean.Impl.ISA.X86.VerifyUnlockSecpTrace

/-!
  # One complete checked x86-64 verifier return for a strict signature

  The width decision selects the appropriate compact path. An
  out-of-range scalar may need two real compact calls after the
  initializer. The selected responses supply the same object to
  normalization and verification.

  Checked claims:
  * The actual compact path and the verifier suffix give a common
    checked return state for all admitted strict inputs.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- This trace links the parser calls, the optional failed compact
attempt, the final call, normalization and verification to a single
checker return carrying the observed result. -/
def StrictTrace (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (y k last : State) (ok : Bool) : Prop :=
  VerifierResult y last ok ∧
  ∃ b e w q choice r s u out a t c z, AtPublicParser key y k ∧ PublicReply encode k b ∧
    AtDerEntry signature y b e ∧ AtCompact e w ∧ CompactReply w q ∧
    CompactResult sig (ShaReply.argument w.mem (w.regs 2) 64) 1
      (ShaReply.argument q.mem (w.regs 6) 64) ∧
    StrictChoice left right b e q choice ∧ Tried sig left right b e choice r ∧
    StrictRequest (strictReset left right)
      (compactField (keptDigits left right) ++ compactField (keptDigits right left)) b e r s ∧
    PairReply sig s u ∧ ParsedDer sig (compactField (keptDigits left right))
      (compactField (keptDigits right left)) y b e u out ∧
    KeyResult encode key 1 (ShaReply.argument out.mem verifySP 64) ∧
    NormalizeRequest y out a ∧ NormalizeReply sig a t ∧ Normalized sig y b out t ∧
    VerifyRequest y t c ∧ VerifyReply encode sig c z ∧ Returns permissions z (· = last)

/-- An admitted response at every requested service gives a single
trace with the same key, compact object and returned verification bit. -/
theorem StrictChecked.verified {ok : Bool}
    (h : StrictChecked encode sig signature key left right y k)
    (suffix : AfterPair encode sig key (compactField (keptDigits left right))
      (compactField (keptDigits right left)) y ok) :
    ∃ last, StrictTrace encode sig signature key left right y k last ok := by
  obtain ⟨sec, ⟨b, pub⟩, enter⟩ := h
  obtain ⟨e, w, der, init, ⟨q, zero⟩, choose⟩ := enter b pub
  obtain ⟨clear, keyObj, choice, branch, plan⟩ := choose q zero
  obtain ⟨r, trial, s, req, ⟨u, compact⟩, complete⟩ := plan.witness
  obtain ⟨out, parsed⟩ := complete u compact
  rw [← parsed.publicKey] at keyObj
  obtain ⟨a, call, ⟨t, reply⟩, run⟩ := suffix b e u out parsed keyObj
  obtain ⟨norm, c, verify, ⟨z, response⟩, done⟩ := run t reply
  obtain ⟨before, last, ran, decode, step, result⟩ := done z response
  exact ⟨last, result, b, e, w, q, choice, r, s, u, out, a, t, c, z, sec, pub,
    der, init, zero, clear, branch, trial, req, compact, parsed, keyObj,
    call, reply, norm, verify, response, ⟨before, last, ran, decode, step, rfl⟩⟩

/-- The verifier result is the one in the final trace state. -/
theorem StrictTrace.result {ok : Bool}
    (h : StrictTrace encode sig signature key left right y k out ok) :
    VerifierResult y out ok := h.1

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
