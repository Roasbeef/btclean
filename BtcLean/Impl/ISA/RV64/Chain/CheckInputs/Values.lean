import BtcLean.Consensus.InputsValid
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Regs

/-!
# The amounts and the heights of the first inputs

Checked claims:

* `firstValue_next`: the amounts with one more input.
* `FirstMature.next`: the heights with one more input.
* `each_found`: every input has a coin when `Tx.inputCoins?` finds all of them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

/-- The amounts of the first `i` inputs. -/
def firstValue (utxos : UtxoSet) (tx : Tx) (i : Nat) : Nat :=
  ((tx.body.spends.take i).map utxos.valueAt).sum

/-- The first `i` inputs spend coins that the block may spend. -/
def FirstMature (utxos : UtxoSet) (tx : Tx) (height i : Nat) : Prop :=
  ∀ j < i, ∀ lt : j < tx.body.inputs.val.length, ∀ coin,
    utxos.lookup tx.body.inputs.val[j].prevout = some coin → coin.Mature height

/-- The amounts with one more input. -/
theorem firstValue_next (lt : i < tx.body.inputs.val.length) {coin : Coin}
    (found : utxos.lookup tx.body.inputs.val[i].prevout = some coin) :
    firstValue utxos tx (i + 1) = firstValue utxos tx i + coin.output.value.toNat := by
  have lt' : i < tx.body.spends.length := by
    rw [TxBody.spends, List.length_map]
    exact lt
  rw [firstValue, firstValue, List.take_succ_eq_append_getElem lt', List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  congr 1
  rw [show tx.body.spends[i] = tx.body.inputs.val[i].prevout by simp [TxBody.spends],
    UtxoSet.valueAt, found]
  rfl

/-- The amounts grow with the number of inputs. -/
theorem firstValue_mono {j : Nat} (le : i ≤ j) : firstValue utxos tx i ≤ firstValue utxos tx j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [firstValue, firstValue, List.take_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- One more coin that the block may spend. -/
theorem FirstMature.next (h : FirstMature utxos tx height i) {lt : i < tx.body.inputs.val.length}
    {coin : Coin} (found : utxos.lookup tx.body.inputs.val[i].prevout = some coin)
    (mature : coin.Mature height) : FirstMature utxos tx height (i + 1) := by
  intro j small lt' coin' found'
  rcases Nat.lt_succ_iff_lt_or_eq.mp small with small | rfl
  · exact h j small lt' coin' found'
  · rw [found] at found'
    cases found'
    exact mature

/-- An input of a transaction with all its coins has a coin. -/
theorem each_found (all : (tx.inputCoins? utxos).isSome = true) (plain : ¬tx.Coinbase)
    (lt : i < tx.body.inputs.val.length) :
    ∃ coin, utxos.lookup tx.body.inputs.val[i].prevout = some coin := by
  cases found : utxos.lookup tx.body.inputs.val[i].prevout with
  | none =>
    rw [one_missing plain lt found] at all
    cases all
  | some coin => exact ⟨coin, rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
