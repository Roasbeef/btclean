import SailExecuteKeyBooleanThrough

/-!
  # Continuing after the measured pop

  Keep the selected transaction and comparison states on the
  path for every hash response.

  Checked claims:
  * Every hash scratch assignment has a connected witness.
  * Any checked continuation can use the same endpoints.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P Q : State → State → State → State → Prop}

/-- A chosen hash scratch assignment has a single connected
path from the selected input through the measured Boolean. -/
theorem ThroughBoolean.witness (run : ThroughBoolean tx coins i input coin h signature key P)
    (first second third : Memory) :
    ∃ c z v t s out u, DigestRun tx coins i input coin h signature key first second third c z ∧
      LiteralPath tx i input h signature key z v ∧
      EqualRecord tx.body i h key v t s ∧
      BooleanRecord (verifierMemory tx.body i input input.scriptSig.code.val h)
        input.scriptSig.code.val h signature key v s out u ∧ P v s out u := by
  obtain ⟨c, z, v, t, s, before, path, result, out, u, done, next⟩ :=
    ThroughCompare.witness run first second third
  exact ⟨c, z, v, t, s, out, u, before, path, result, done, next⟩

/-- A continuation receives the original call and tested bit for
each hash response, including the same intermediate comparison. -/
theorem ThroughBoolean.extend (run : ThroughBoolean tx coins i input coin h signature key P)
    (step : ∀ z v t s out u, LiteralPath tx i input h signature key z v →
      EqualRecord tx.body i h key v t s →
      BooleanRecord (verifierMemory tx.body i input input.scriptSig.code.val h)
        input.scriptSig.code.val h signature key v s out u →
      P v s out u → Q v s out u) :
    ThroughBoolean tx coins i input coin h signature key Q := by
  apply ThroughCompare.extend run
  rintro z v t s path result ⟨out, u, done, next⟩
  exact ⟨out, u, done, step z v t s out u path result done next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughBoolean.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughBoolean.extend

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
