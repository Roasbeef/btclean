import SailExecuteKeyVerifyReplies

/-!
  # Two EQUALVERIFY outcomes for the same paired comparison

  Use the measured digest and script to distinguish a direct nil
  return from the two runtime calls on mismatch.

  Checked claims:
  * One connected paired return exists for each scratch choice.
  * Both alternatives supply the existing verifier contract.
  * Continuing a path preserves the response quantifiers.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (VerifyResult)

set_option maxRecDepth 65536

variable {u y : State} {stringScratch boxScratch : Memory} {h : List UInt8} {key : Script.Token}
  {P Q : State → Prop}

/-- The actual digest and commitment determine which of the two
paired verifier returns is available. -/
def VerifyPath (stringScratch boxScratch : Memory) (h : List UInt8)
    (key : Script.Token) (u y : State) : Prop :=
  (Hash160.hash160 key.data = h ∧ PairedExit u y 0 0) ∨
  (Hash160.hash160 key.data ≠ h ∧ FailurePath stringScratch boxScratch u y)

/-- Both paired branches supply the existing client return with
their original scratch choices. -/
theorem VerifyPath.client (run : VerifyPath stringScratch boxScratch h key u y) :
    VerifyResult stringScratch boxScratch h key u y := by
  rcases run with ⟨same, exit⟩ | ⟨different, path⟩
  · exact .inl ⟨same, exit.1⟩
  exact .inr ⟨different, path.client⟩

/-- A matching result continues immediately. A mismatch continues
under both admitted runtime responses. -/
def VerifyFlow (stringScratch boxScratch : Memory) (h : List UInt8)
    (key : Script.Token) (u : State) (next : State → Prop) : Prop :=
  (Hash160.hash160 key.data = h ∧ ∃ y, PairedExit u y 0 0 ∧ next y) ∨
  (Hash160.hash160 key.data ≠ h ∧ ThroughFailure stringScratch boxScratch u next)

/-- A choice of scratch bytes determines a nonempty paired path
to the returned verifier state. -/
theorem VerifyFlow.witness (run : VerifyFlow stringScratch boxScratch h key u P) :
    ∃ y, VerifyPath stringScratch boxScratch h key u y ∧ P y := by
  rcases run with ⟨same, y, exit, next⟩ | ⟨different, flow⟩
  · exact ⟨y, .inl ⟨same, exit⟩, next⟩
  obtain ⟨y, path, next⟩ := flow.witness
  exact ⟨y, .inr ⟨different, path⟩, next⟩

/-- Each permitted continuation receives its paired return and
the same comparison. -/
theorem VerifyFlow.extend (run : VerifyFlow stringScratch boxScratch h key u P)
    (step : ∀ y, VerifyPath stringScratch boxScratch h key u y → P y → Q y) :
    VerifyFlow stringScratch boxScratch h key u Q := by
  rcases run with ⟨same, y, exit, next⟩ | ⟨different, flow⟩
  · exact .inl ⟨same, y, exit, step y (.inl ⟨same, exit⟩) next⟩
  exact .inr ⟨different, flow.extend (fun y path => step y (.inr ⟨different, path⟩))⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.VerifyPath.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.VerifyFlow.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.VerifyFlow.extend

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
