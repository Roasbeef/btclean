import SailVerifyKeyHashEquality

/-!
  # The measured RV64 comparison result of the signed fixture

  Checked claims:
  * With the third input's actual transaction memory, the signed
    transaction reaches the post-release interpreter with a match.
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

open Spend.LegacyHashExample (Fixture signedAll)

/-- At a fixture's comparison the result register is one. Both
the paired key request and the exact digest return are witnessed. -/
def Matched (f : Fixture) : Prop :=
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  ∃ ptr address array fresh, ∃ x out last : State,
    @Observed supplied f.input.scriptSig.code.val f.hash f.signature.data f.key.data
      ptr address array fresh x out last ∧
    last.pc = coreRV64EvalScriptBase + 6270 ∧ last.regs 8 = 1 ∧
    Loaded permissions Images last.mem

/-- An actual post-release state in the paired path for the signed
ALL fixture records equality and keeps every image available. -/
theorem matched : Matched signedAll := by
  let f := signedAll
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  have run := equality f.seq f.pk f.size
  obtain ⟨ptr, address, array, fresh, x, out, last, run, pc, images, bit, _⟩ :=
    run.witness
  rw [ite_eq_left f.same] at bit
  exact ⟨ptr, address, array, fresh, x, out, last, run, pc, bit, images⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.matched

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
