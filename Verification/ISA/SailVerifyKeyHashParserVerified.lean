import SailVerifyKeyHashParserParsed

/-!
  # The paired verifier after a lax parse

  Checked claims:
  * The actual compact parser output supplies normalization
    and verification. Every admitted run reaches the
    paired return with its original Boolean.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open VerifySequencePool (move)
open Core.SecpParse (LaxFields Faithful compactField keptDigits)

variable {s t u v w a b c d e f g j k l n o out : State}
  {left right signature key hash : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {upper : Bool} {ptr : Word} {len : Nat}

/-- The measured parser, normalization and verification requests
give paired client steps through the returned result. -/
def Verified (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (pad skip : Nat)
    (s v t n o : State) (ok : Bool) : Prop :=
  VerifierResult s v n o ok ∧ SigReturn n o ∧ Loaded permissions Images o.mem ∧
    ∃ out j k l, Parsed encode sig signature key left right pad skip s v t out ∧
      NormalizeRequest v out j ∧ PairedPath out j ∧ NormalizeReply sig j k ∧
      Normalized sig v t out k ∧ VerifyRequest v k l ∧ PairedPath k l ∧ VerifyReply encode sig l n

/-- A verifier return on a lax pair preserves each admitted reply
and its exact checked result through the paired execution. -/
theorem verified (images : Loaded permissions Images s.mem)
    (run : Lax.Returned encode sig signature key left right pad skip s v t n o ok) :
    Verified encode sig signature key left right pad skip s v t n o ok := by
  obtain ⟨result, out, j, k, l, parsed, req, answer, norm, call, reply⟩ := run
  obtain ⟨fields, here⟩ := parse images parsed
  obtain ⟨setup, normalized⟩ := normalize here req answer
  obtain ⟨check, ret, kept⟩ := verify normalized call reply result
  exact ⟨result, ret, kept, out, j, k, l, fields, req, setup, answer, norm, call, check, reply⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.verified

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
