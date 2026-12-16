import SailExecuteKeyLiteralThrough
import BtcLean.Impl.ISA.Spend.LegacyHashAllFields
import BtcLean.Impl.ISA.Spend.KeyHashBoundary

/-!
  # Reading equal and unequal operands on the same signed input

  Use the signed transaction twice. On the second run, change only
  the first commitment byte in its selected coin. This checks both
  measurements without assuming how comparison will return.

  Checked claims:
  * The top two operands agree for the original coin and differ for
    the modified coin, for every preceding response.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (keyHashLength)
open Spend.LegacyHashExample (Fixture allCoins AllFields signedAll signedAll_fields)
open Spend.KeyHashBoundary (changeFirst changeFirst_ne)

set_option maxRecDepth 65536

variable {h : List UInt8} {coins : List Coin} {coin : Coin}

/-- The paired handler and its readback share an invocation for
each independent assignment of hash scratch. -/
def LiteralExample (f : Fixture) (coins : List Coin) (coin : Coin) (h : List UInt8) : Prop :=
  ThroughLiteral f.tx coins 2 f.input coin h f.signature f.key
      (fun v => LiteralView v f.tx.body 2 f.hash h) ∧
    ∀ first second third, ∃ c t v,
      DigestRun f.tx coins 2 f.input coin h f.signature f.key first second third c t ∧
      LiteralPath f.tx 2 f.input h f.signature f.key t v ∧
      LiteralView v f.tx.body 2 f.hash h

/-- Changing just the first commitment byte preserves the script size,
amount and provenance of the selected coin. -/
def changedCoin (f : Fixture) : Coin :=
  {f.coin with output := {f.coin.output with scriptPubKey :=
    ⟨⟨Script.payToPubKeyHashScript (changeFirst f.hash), by
      rw [keyHashLength (changeFirst_ne f.size).1]
      decide⟩⟩}}

/-- The changed example replaces the coin for input two. -/
def changedCoins (f : Fixture) : List Coin := allCoins.set 2 (changedCoin f)

private theorem exampleAt {f : Fixture} (fields : AllFields f)
    (spent : coins[2]? = some coin)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    LiteralExample f coins coin h := by
  obtain ⟨⟨_, weight, member⟩, _⟩ := fields
  have run := literal_of_weight weight member f.selected spent f.seq pk size
  rw [f.same] at run
  exact ⟨run, run.witness⟩

/-- The same signature and key reach a matching pair on the original
coin and an unequal pair on the coin with one changed byte. -/
theorem literalExamples :
    let f := signedAll
    f.hash ≠ changeFirst f.hash ∧
    LiteralExample f allCoins f.coin f.hash ∧
    LiteralExample f (changedCoins f) (changedCoin f) (changeFirst f.hash) := by
  intro f
  obtain ⟨size, ne⟩ := changeFirst_ne f.size
  exact ⟨ne, exampleAt signedAll_fields signedAll_fields.2.2.1 f.pk f.size,
    exampleAt signedAll_fields rfl rfl size⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.literalExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
