import SailVerifyKeyHashSignature

/-!
  # A checked RV64 signature helper arrival for the selected pair

  Checked claims:
  * With the supplied third input, each fixture reaches the paired
    helper. The signed and incorrect ALL signatures use their own bytes.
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

open Spend.LegacyHashExample (Fixture signedAll invalidAll)

/-- The original Write, all four replies, comparison and helper
entry belong to a single path under this transaction and coin. -/
def ReachedCall (f : Fixture) : Prop :=
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  ∃ ptr address array fresh, ∃ x out last z t : State,
    @Observed supplied f.input.scriptSig.code.val f.hash f.signature.data f.key.data
      ptr address array fresh x out last ∧
    @AtHandler supplied f.hash f.signature.data f.key.data ptr address array last z ∧
    @SignatureCall supplied f.hash f.signature.data f.key.data ptr address array z t

/-- The actual two pushes and their key commitment provide one
witness of the call with this fixture's original operands. -/
theorem reachedCall (f : Fixture) : ReachedCall f := by
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  have run := reachSignature f.seq f.pk f.size f.same
  obtain ⟨ptr, address, array, fresh, x, out, last, z, observed, entered, t, step⟩ :=
    run.witness
  exact ⟨ptr, address, array, fresh, x, out, last, z, t, observed, entered, step⟩

/-- The valid and invalid ALL examples reach the same helper with
their own keys, signatures, inputs and selected caller memory. -/
theorem allCalls : ReachedCall signedAll ∧ ReachedCall invalidAll :=
  ⟨reachedCall _, reachedCall _⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.reachedCall
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.allCalls

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
