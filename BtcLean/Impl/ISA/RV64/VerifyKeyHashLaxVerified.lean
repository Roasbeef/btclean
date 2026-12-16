import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxVerify

/-!
  # Every response to the RV64 lax verifier

  Checked claims:
  * The measured key, digest and signature supply an inhabited verification path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent LaxFields compactField keptDigits Faithful)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args EmptySlot)
open Strict (Route Transfer)
variable
  {ptr address array : Word} {hash signature key left right : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g v w z : State} {pad skip : Nat}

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
    (limit : signature.length ≤ 520)
    (pair : LaxFields signature.dropLast left right pad skip) :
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
    fun _ => finish check rep start run.1 size shape limit pair parsed norm⟩

/-- A valid key and a measured lax signature give the original checker
its independent test result on every admissible verifier response. -/
theorem verify (start : CheckerResumed hash signature key ptr address array
    r q digest s) (rep : Faithful encode sig) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (limit : signature.length ≤ 520)
    (good : Spend.keyParses key = true)
    (pair : LaxFields signature.dropLast left right pad skip) :
    ∃ v t, Verified encode sig signature key left right pad skip s v t (returnedTest s) := by
  obtain ⟨v, t, parsed⟩ := parse start rep size shape limit good pair
  exact ⟨v, t, parsed.verified rep start size shape limit pair⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
