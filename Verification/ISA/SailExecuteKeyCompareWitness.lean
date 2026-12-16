import SailExecuteKeyCompareThrough

/-!
  # Continuing from the paired equality result

  Keep the comparison endpoints when selecting a concrete scratch
  assignment or taking the next checked branch.

  Checked claims:
  * Every scratch assignment has a connected witness.
  * Any further implementation proof sees the same comparison.
  * The earlier checked client follows from these paired paths.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P Q : State → State → State → Prop}

/-- A concrete choice of the three hash responses has a paired
comparison on the same reached handler and operand states. -/
theorem ThroughCompare.witness (run : ThroughCompare tx coins i input coin h signature key P)
    (first second third : Memory) :
    ∃ c z v s t, DigestRun tx coins i input coin h signature key first second third c z ∧
      LiteralPath tx i input h signature key z v ∧
      EqualRecord tx.body i h key v s t ∧ P v s t := by
  obtain ⟨c, z, v, before, path, s, t, compared, next⟩ :=
    ThroughLiteral.witness run first second third
  exact ⟨c, z, v, s, t, before, path, compared, next⟩

/-- A continuation from the paired comparison extends every
admitted hash service response. -/
theorem ThroughCompare.extend (run : ThroughCompare tx coins i input coin h signature key P)
    (step : ∀ z v s t, LiteralPath tx i input h signature key z v →
      EqualRecord tx.body i h key v s t → P v s t → Q v s t) :
    ThroughCompare tx coins i input coin h signature key Q := by
  apply ThroughLiteral.extend run
  rintro z v path ⟨s, t, result, next⟩
  exact ⟨s, t, result, step z v s t path result next⟩

/-- The paired comparison implies the ordinary checked client on
the selected memory with the same primitive response quantifiers. -/
theorem ThroughCompare.client (run : ThroughCompare tx coins i input coin h signature key P) :
    EngineWitness.KeyHash.ComparisonIn
      (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h signature key := by
  apply (ThroughDigest.client run).continueWith
  rintro _ _ _ _ ⟨z, back, v, path, s, t, result, _⟩
  obtain ⟨a, b, _, _, ready, _, pushed, _, _, call⟩ := path.call
  exact ⟨z, a, b, v, back, ready, pushed, call, result.code, result.guard,
    t, result.run.result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughCompare.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughCompare.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughCompare.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
