import SailVerifyKeyHashNormalize

/-!
  # The verifier returns the measured Boolean to the checker

  Checked claims:
  * The parser, normalization and verify responses all belong
    to the paired run returning to the original checker at +342.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open BtcLean.Secp256k1

variable {s t u v w a b c d e f g j k l n o out : State}
  {left right signature key : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}

/-- Client instructions and all five measured service replies
connect the resumed checker to its returned Boolean. -/
def Verified (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (s v t n o : State) (ok : Bool) : Prop :=
  VerifierResult s v n o ok ∧ SigReturn n o ∧ Loaded permissions Images o.mem ∧
    ∃ out j k l, ParsedPair encode sig signature key left right s v t out ∧
      NormalizeRequest v out j ∧ PairedPath out j ∧ NormalizeReply sig j k ∧
      Normalized sig v t out k ∧ VerifyRequest v k l ∧ PairedPath k l ∧ VerifyReply encode sig l n

/-- The paired DER return carries every image needed by the verifier. -/
theorem ParsedPair.images (run : ParsedPair encode sig signature key left right s v t out) :
    Loaded permissions Images out.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, kept⟩ := run
  exact kept

/-- Every admitted run from this hash return through the five
replies pairs with Sail and resumes the same checker. -/
theorem verified (images : Loaded permissions Images s.mem)
    (run : VerifiedRun encode sig signature key left right s v t n o ok) :
    Verified encode sig signature key left right s v t n o ok := by
  obtain ⟨result, out, j, k, l, parse, req, answer, norm, call, reply⟩ := run
  have checkedPair := parsePair images parse
  obtain ⟨setup, normalized⟩ := normalize checkedPair.images req answer
  obtain ⟨check, ret, kept⟩ := verify normalized call reply result
  exact ⟨result, ret, kept, out, j, k, l, checkedPair, req, setup, answer, norm, call, check, reply⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ParsedPair.images
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.verified

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
