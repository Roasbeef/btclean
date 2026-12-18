import SailExecuteKeyVerifyThrough

/-!
  # A paired path through the equality dispatcher

  Every concrete scratch family follows a single path from the
  selected input. The public suffix consumes the reached state.

  Checked claims:
  * A connected witness exists for each of the five choices.
  * Every admitted invocation supports a checked continuation.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory VerifiedEqual)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P Q : State → State → Prop}

/-- A single connected paired path follows the selected spend
through three hash choices and both optional error choices. -/
def VerifyRun (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (first second third left right : Memory) (y result : State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig h
  ∃ c z v t s out u, DigestRun tx coins i input coin h signature key first second third c z ∧
    LiteralPath tx i input h signature key z v ∧ EqualRecord tx.body i h key v t s ∧
    BooleanRecord m sig h signature key v s out u ∧ VerifyPath left right h key u y ∧
    VerifiedEqual m sig h signature key v s out u y left right ∧ DispatcherExit y result

/-- Every choice of scratch supplies a paired execution on the
same selected transaction and a continuation after dispatch. -/
theorem ThroughVerify.witness (run : ThroughVerify tx coins i input coin h signature key P)
    (first second third left right : Memory) :
    ∃ y result, VerifyRun tx coins i input coin h signature key
      first second third left right y result ∧ P y result := by
  obtain ⟨c, z, v, t, s, out, u, digest, path, compared, done, flow⟩ :=
    ThroughBoolean.witness run first second third
  obtain ⟨y, branch, checked, result, exit, next⟩ := (flow left right).witness
  exact ⟨y, result, ⟨c, z, v, t, s, out, u, digest, path, compared,
    done, branch, checked, exit⟩, next⟩

/-- Each continuation sees the same reached handler and verified
result for all hash and runtime choices. -/
theorem ThroughVerify.extend (run : ThroughVerify tx coins i input coin h signature key P)
    (step : ∀ z v s out u left right y result, LiteralPath tx i input h signature key z v →
      VerifyPath left right h key u y →
      VerifiedEqual (verifierMemory tx.body i input input.scriptSig.code.val h)
        input.scriptSig.code.val h signature key v s out u y left right →
      DispatcherExit y result → P y result → Q y result) :
    ThroughVerify tx coins i input coin h signature key Q := by
  apply ThroughBoolean.extend run
  intro z v _ s out u path _ _ flow left right
  apply (flow left right).extend
  rintro y branch ⟨checked, result, exit, next⟩
  exact ⟨checked, result, exit, step z v s out u left right y result
    path branch checked exit next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughVerify.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughVerify.extend

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
