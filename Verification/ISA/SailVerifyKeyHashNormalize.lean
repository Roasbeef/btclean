import SailVerifyKeyHashParsePair

/-!
  # Normalize and verify using the actual secp256k1 calls

  Checked claims:
  * The paired verifier uses the measured in-place object
    and returns the checked signature result at the real link.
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

/-- Normalize in place under the original argument and scratch
checks. The admitted output leaves the installed code unchanged. -/
theorem normalize (images : Loaded permissions Images out.mem)
    (request : NormalizeRequest v out j) (reply : NormalizeReply sig j k) :
    PairedPath out j ∧ Loaded permissions Images k.mem := by
  obtain ⟨here, call⟩ := CoreSequence.paired images (checked request.1.path)
  obtain ⟨_, _, _, _, _, post⟩ := reply
  exact ⟨call (by rw [request.1.text.1]; decide),
    parserImages here request.1.scratch.2.2.1 request.2.2.2 post⟩

/-- The actual verify call and permitted scratch leave a paired
return to the checker's next instruction, with all images intact. -/
theorem verify (images : Loaded permissions Images k.mem)
    (request : VerifyRequest v k l) (reply : VerifyReply encode sig l n)
    (result : VerifierResult s v n o ok) :
    PairedPath k l ∧ SigReturn n o ∧ Loaded permissions Images o.mem := by
  obtain ⟨here, call⟩ := CoreSequence.paired images (checked request.call.path)
  obtain ⟨_, _, _, _, _, post⟩ := reply
  have after := verifyImages here request.call.scratch.2.2.1 post
  exact ⟨call (by rw [request.call.text.1]; decide), ending after .refl result.path⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.normalize
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.verify

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
