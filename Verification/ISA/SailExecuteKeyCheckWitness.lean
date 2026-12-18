import SailExecuteKeyCheckThrough

/-!
  # Connected paths through the final locking dispatch

  Keep the handler entry from the same path. Its measured
  memory is also the ordinary checked caller memory.

  Checked claims:
  * Every paired scratch family has a witness.
  * The matched path implies the original checked CHECKSIG client.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P Q : State → Prop}

/-- Each assignment of scratch has a concrete handler entry
after the same verification result. -/
theorem ThroughCheck.witness (run : ThroughCheck tx coins i input coin h signature key P)
    (first second third left right : Memory) :
    ∃ y result a, VerifyRun tx coins i input coin h signature key
      first second third left right y result ∧
      CheckPath tx i input h signature key result a ∧ P a := by
  obtain ⟨y, result, path, a, call, next⟩ :=
    ThroughVerify.witness run first second third left right
  exact ⟨y, result, a, path, call, next⟩

/-- A continuation receives this handler with both original
operands for every preceding service response. -/
theorem ThroughCheck.extend (run : ThroughCheck tx coins i input coin h signature key P)
    (step : ∀ result a, CheckPath tx i input h signature key result a → P a → Q a) :
    ThroughCheck tx coins i input coin h signature key Q := by
  apply ThroughVerify.extend run
  rintro _ _ _ _ _ _ _ _ result _ _ _ _ ⟨a, call, next⟩
  exact ⟨a, call, step result a call next⟩

/-- The paired handler implies the original checked path with its
full reply quantifiers and the very same postcondition. -/
theorem ThroughCheck.client (run : ThroughCheck tx coins i input coin h signature key P) :
    EngineWitness.KeyHash.CheckSigThroughIn
      (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h signature key P := by
  apply (ThroughDigest.client run).continueWith
  rintro _ _ _ _ ⟨t, back, v, path, _, s, compared, out, u, _, flow⟩
  obtain ⟨a, b, _, _, ready, _, pushed, _, _, call⟩ := path.call
  refine ⟨t, a, b, v, back, ready, pushed, call, compared.code, compared.guard,
    s, out, u, ?_⟩
  intro left right
  obtain ⟨y, _, done, result, exit, entered, reached, next⟩ := (flow left right).witness
  obtain ⟨z, _, current, _, _, invoked⟩ := reached.call
  exact ⟨y, result, z, entered, done, exit.1, current, invoked, reached.code, next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughCheck.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughCheck.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughCheck.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
