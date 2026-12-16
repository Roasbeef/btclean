import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubVerified

/-!
  # Returning the RV64 signature verdict to the checker

  The three parser calls and the normalization and verification
  calls have separate witnesses. All admissible combinations
  reach the checker with the independent Boolean in x10.

  Checked claims:
  * Every five-call path returns the original signature test.
  * Each step has an admissible reply on the same run.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

open Core.SecpParse (compactResult NormalizeResult VerifyResult Faithful)
variable {sig : Nat → Nat → Vector UInt8 64} {pairBytes normBytes keyBytes : List UInt8}

open Core.SecpParse (normalizeResult normalizeCode verifyCode verifyResult)
variable {j k l n o z' : State} {ok : Bool} {site link : Word} {image : Array (BitVec 8)}

/-- Once the two parser objects are present, every admissible pair
of service replies returns the same Boolean to the checker. -/
def AfterPairReturn (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (s v t out : State) (ok : Bool) : Prop :=
  ∃ j, NormalizeRequest v out j ∧ (∃ k, NormalizeReply sig j k) ∧
    ∀ k, NormalizeReply sig j k → Normalized sig v t out k ∧
      ∃ l, VerifyRequest v k l ∧ (∃ n, VerifyReply encode sig l n) ∧
        ∀ n, VerifyReply encode sig l n → ∃ o, VerifierResult s v n o ok

/-- The same reached parser, initializer, compact, normalization and
verification calls all have witnesses and agree on the checker bit. -/
def VerifiedPair (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (s v t : State) (ok : Bool) : Prop :=
  PairChecked encode sig signature key left right s v t ∧
    ∀ a g out, ParsedDer encode sig key left right v t a g out →
      AfterPairReturn encode sig s v t out ok

/-- One concrete run has all five admissible replies followed by
a checked return to the original checker. -/
def VerifiedRun (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (s v t n o : State) (ok : Bool) : Prop :=
  VerifierResult s v n o ok ∧
    ∃ out j k l, PairRun encode sig signature key left right s v t out ∧
      NormalizeRequest v out j ∧ NormalizeReply sig j k ∧ Normalized sig v t out k ∧
      VerifyRequest v k l ∧ VerifyReply encode sig l n

/-- The actual call arguments give an admissible run to a retired
return for the same expected outcome. -/
theorem VerifiedPair.witness
    (h : VerifiedPair encode sig signature key left right s v t ok) :
    ∃ n o, VerifiedRun encode sig signature key left right s v t n o ok := by
  obtain ⟨out, run⟩ := h.1.witness
  have reached := run
  obtain ⟨_, _, _, a, _, _, _, _, _, g, _, _, _, _, _, _, _, _, _, parsed⟩ := reached
  obtain ⟨j, call, ⟨k, reply⟩, next⟩ := h.2 a g out parsed
  obtain ⟨norm, l, req, ⟨n, answer⟩, last⟩ := next k reply
  obtain ⟨o, back⟩ := last n answer
  exact ⟨n, o, back, out, j, k, l, run, call, reply, norm, req, answer⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked verifier always restores the post-hash caller with
a result equal to the signature test on its original three operands. -/
theorem PairChecked.verified
    (run : PairChecked encode sig signature key left right s v t)
    (rep : Faithful encode sig)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key)
    (pair : Pair32 signature.dropLast left right) :
    VerifiedPair encode sig signature key left right s v t (returnedTest s) := by
  refine ⟨run, ?_⟩
  intro a g out parsed
  have source := start.memory.inputs.image
  obtain ⟨j, call⟩ := parsed.normalize run.1 source size
  refine ⟨j, call, call.reply parsed pair, ?_⟩
  intro k reply
  have norm := call.resume parsed reply
  obtain ⟨l, check⟩ := norm.verify run.1 source size
  exact ⟨norm, l, check, check.reply parsed norm run.1,
    fun _ => check.finish rep start run.1 size shape pair parsed norm⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
