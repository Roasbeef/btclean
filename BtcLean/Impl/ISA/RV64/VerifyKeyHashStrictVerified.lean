import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictVerify

/-!
  # A complete RV64 verifier path through the retained pair

  The compact response used by normalization and the eventual
  verification return are on the same path, including when a
  second compact call followed a rejected first pair.

  Checked claims:
  * All service calls admit witnesses.
  * Every reply sequence restores the checker with the independent result.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}


/-- The same reached parser, initializer, compact, normalization and
verification calls all have witnesses and agree on the checker bit. -/
def Verified (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (pad skip : Nat)
    (s v t : State) (ok : Bool) : Prop :=
  Checked encode sig signature key left right pad skip s v t ∧
    ∀ a g out, ParsedDer encode sig key (compactField (keptDigits left right))
        (compactField (keptDigits right left)) v t a g out →
      AfterPairReturn encode sig s v t out ok

/-- One concrete run has every reached reply followed by
a checked return to the original checker. -/
def Returned (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (pad skip : Nat)
    (s v t n o : State) (ok : Bool) : Prop :=
  VerifierResult s v n o ok ∧
    ∃ out j k l, Run encode sig signature key left right pad skip s v t out ∧
      NormalizeRequest v out j ∧ NormalizeReply sig j k ∧ Normalized sig v t out k ∧
      VerifyRequest v k l ∧ VerifyReply encode sig l n

/-- The actual call arguments give an admissible run to a checked
return for the same expected outcome. -/
theorem Verified.witness
    (h : Verified encode sig signature key left right pad skip s v t ok) :
    ∃ n o, Returned encode sig signature key left right pad skip s v t n o ok := by
  obtain ⟨out, run⟩ := h.1.witness
  have reached := run
  obtain ⟨_, _, _, a, _, _, _, _, g, _, _, _, _, _, _, _, _, parsed⟩ := reached
  obtain ⟨j, call, ⟨k, reply⟩, next⟩ := h.2 a g out parsed
  obtain ⟨norm, l, req, ⟨n, answer⟩, last⟩ := next k reply
  obtain ⟨o, back⟩ := last n answer
  exact ⟨n, o, back, out, j, k, l, run, call, reply, norm, req, answer⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked verifier always restores the post-hash caller with
a result equal to the signature test on its original three operands. -/
theorem Checked.verified
    (run : Checked encode sig signature key left right pad skip s v t)
    (rep : Faithful encode sig)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key)
    (pair : StrictFields signature.dropLast left right pad skip) :
    Verified encode sig signature key left right pad skip s v t (returnedTest s) := by
  refine ⟨run, ?_⟩
  intro a g out parsed
  have source := start.memory.inputs.image
  obtain ⟨j, call⟩ := parsed.normalize run.1 source size
  refine ⟨j, call, call.reply parsed pair.compactPair, ?_⟩
  intro k reply
  have norm := call.resume parsed reply
  obtain ⟨l, check⟩ := norm.verify run.1 source size
  exact ⟨norm, l, check, check.reply parsed norm run.1,
    fun _ => finish check rep start run.1 size shape pair parsed norm⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
