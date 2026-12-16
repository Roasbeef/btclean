import SailExecuteKeyCompareWitness
import SailExecuteKeyLiteralExamples

/-!
  # Opposite comparison results on the same signed transaction

  Both runs pop the same key digest. Changing the first byte of
  the locking commitment changes the bit returned by the actual
  memory comparison.

  Checked claims:
  * The original input returns one and its modified commitment
    returns zero at opcodeEqual +108, for every hash response.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior)
open Spend.LegacyHashExample (Fixture allCoins AllFields signedAll signedAll_fields)
open Spend.KeyHashBoundary (changeFirst changeFirst_ne)

set_option maxRecDepth 65536

variable {h : List UInt8} {coins : List Coin} {coin : Coin}

/-- The measured comparison returns the stated bit on every
admitted response and has a witness for each scratch assignment. -/
def CompareExample (f : Fixture) (coins : List Coin) (coin : Coin) (h : List UInt8)
    (bit : Word) : Prop :=
  ThroughCompare f.tx coins 2 f.input coin h f.signature f.key (fun _ _ t => t.regs 10 = bit) ∧
    ∀ first second third, ∃ c z v s t,
      DigestRun f.tx coins 2 f.input coin h f.signature f.key first second third c z ∧
      LiteralPath f.tx 2 f.input h f.signature f.key z v ∧
      EqualRecord f.tx.body 2 h f.key v s t ∧
      t.pc = btcdRV64OpcodeEqualBase + 108 ∧ t.regs 10 = bit

private theorem compareAt {f : Fixture} (fields : AllFields f)
    (spent : coins[2]? = some coin)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) :
    CompareExample f coins coin h (if f.hash = h then 1 else 0) := by
  obtain ⟨⟨_, weight, member⟩, _⟩ := fields
  have run := compare_of_weight weight member f.selected spent f.seq pk size
  rw [f.same] at run
  refine ⟨run, fun first second third => ?_⟩
  obtain ⟨c, z, v, s, t, prior, path, result, bit⟩ := run.witness first second third
  exact ⟨c, z, v, s, t, prior, path, result, result.run.result.2.1, bit⟩

/-- The same transaction gives opposite paired comparison results
when only the selected commitment's first byte changes. -/
theorem compareExamples :
    let f := signedAll
    CompareExample f allCoins f.coin f.hash 1 ∧
    CompareExample f (changedCoins f) (changedCoin f) (changeFirst f.hash) 0 := by
  intro f
  obtain ⟨size, ne⟩ := changeFirst_ne f.size
  have same := compareAt signedAll_fields signedAll_fields.2.2.1 f.pk f.size
  have different := compareAt (coins := changedCoins f) (coin := changedCoin f)
    signedAll_fields rfl rfl size
  rw [ite_eq_left rfl] at same
  rw [ite_eq_right ne] at different
  exact ⟨same, different⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.compareExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
