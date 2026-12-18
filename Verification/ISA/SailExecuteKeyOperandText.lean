import SailExecuteKeyCheckWitness
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigBase

/-!
  # The paired CHECKSIG handler and its stack helper

  Both key and signature pops start in the same CHECKSIG
  image and return through the same stack helper.

  Checked claims:
  * Each supported fetch in these two images agrees with Sail.
  * The pinned entry state supplies the actual instruction bytes.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open EngineWitness.KeyHash (CheckSigCode)

set_option maxRecDepth 65536

variable {m : Memory}

/-- The two linked images used before verifier construction. -/
inductive OperandImages : Word → Array (BitVec 8) → Prop where
  | handler : OperandImages btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig
  | pop : OperandImages btcdRV64NipNBase btcdRV64NipN

/-- Only the charged handler and the stack helper supply instructions. -/
abbrev operandPolicy : Permissions := withinImages ram OperandImages

/-- The two image intervals have no touching instructions. -/
theorem operandGap : Gapped OperandImages := by
  intro a left b right ha hb
  cases ha <;> cases hb
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

private theorem chunk {code : Array (BitVec 8)} {off fuel : Nat} (fits : 256 ≤ fuel)
    (first : halfwordRange code off 256 = true)
    (more : everyHalfword code (off + 512) (fuel - 256) = true) :
    everyHalfword code off fuel = true := by
  simpa only [Nat.add_sub_of_le fits] using halfword_join first more

/-- Each supported instruction fetch in the handler agrees with Sail. -/
theorem checkSigFetches :
    everyHalfword btcdRV64OpcodeCheckSig 0 (btcdRV64OpcodeCheckSig.size / 2) = true := by
  change everyHalfword btcdRV64OpcodeCheckSig 0 1289 = true
  iterate 5
    refine chunk (by decide) (by decide +kernel) ?_
  decide +kernel

/-- The two images at the measured handler agree with their pinned
bytes and each supplies a fetch certificate. -/
theorem operandLoaded (code : CheckSigCode m) : Loaded ram OperandImages m := by
  intro a bytes member
  cases member with
  | handler => exact ⟨code.handler.2.1, code.handler.1, _, checkSigFetches⟩
  | pop => exact ⟨code.nip.2.1, code.nip.1, return_fetches .nip⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.operandGap
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.checkSigFetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.operandLoaded

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
