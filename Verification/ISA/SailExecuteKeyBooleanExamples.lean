import SailExecuteKeyBooleanWitness
import SailExecuteKeyLiteralExamples

/-!
  # Opposite public-key comparison bits on the same input

  The original coin publishes the singleton one. Changing its
  first commitment byte instead publishes the empty slice.

  Checked claims:
  * Both results survive the paired pop on all admitted responses.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory)
open Spend.LegacyHashExample (Fixture allCoins AllFields signedAll signedAll_fields)
open Spend.KeyHashBoundary (changeFirst changeFirst_ne)

set_option maxRecDepth 65536

variable {h : List UInt8} {coins : List Coin} {coin : Coin}

/-- The concrete paired result is the same on all admitted
responses, and each scratch family has a path through that result. -/
def BooleanExample (f : Fixture) (coins : List Coin) (coin : Coin) (h : List UInt8)
    (bit : Word) : Prop :=
  ThroughBoolean f.tx coins 2 f.input coin h f.signature f.key
      (fun _ _ out u => BooleanView out u bit) ∧
    ∀ first second third, ∃ c z v t s out u,
      DigestRun f.tx coins 2 f.input coin h f.signature f.key first second third c z ∧
      LiteralPath f.tx 2 f.input h f.signature f.key z v ∧
      EqualRecord f.tx.body 2 h f.key v t s ∧
      BooleanRecord (verifierMemory f.tx.body 2 f.input f.input.scriptSig.code.val h)
        f.input.scriptSig.code.val h f.signature f.key v s out u ∧ BooleanView out u bit

private theorem booleanAt {f : Fixture} (fields : AllFields f)
    (spent : coins[2]? = some coin)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    BooleanExample f coins coin h (if f.hash = h then 1 else 0) := by
  obtain ⟨⟨_, weight, member⟩, _⟩ := fields
  have run := boolean_of_weight weight member f.selected spent f.seq pk size
  rw [f.same] at run
  exact ⟨run, run.witness⟩

/-- The same transaction gives opposite Boolean returns
when only the selected commitment's first byte changes. -/
theorem booleanExamples :
    let f := signedAll
    BooleanExample f allCoins f.coin f.hash 1 ∧
    BooleanExample f (changedCoins f) (changedCoin f) (changeFirst f.hash) 0 := by
  intro f
  obtain ⟨size, ne⟩ := changeFirst_ne f.size
  have same := booleanAt signedAll_fields signedAll_fields.2.2.1 f.pk f.size
  have different := booleanAt (coins := changedCoins f) (coin := changedCoin f)
    signedAll_fields rfl rfl size
  rw [ite_eq_left rfl] at same
  rw [ite_eq_right ne] at different
  exact ⟨same, different⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
