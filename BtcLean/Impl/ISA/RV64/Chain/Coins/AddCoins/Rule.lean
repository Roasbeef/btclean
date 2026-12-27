import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoin

/-!
# The coins of the first outputs

`AddCoins` goes over the outputs of a transaction and adds one coin for each of them. The
rule `UtxoSet.applyCore` states the same as one insertion of a filtered list.

Checked claims:

* `putFirst_next`: one more output adds one more coin.
* `putFirst_all`: with all outputs this is the second half of the rule.
* `putFirst_later`: the outpoints of later outputs are as before.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

variable {tx : Tx} {coins : UtxoSet} {height i j : Nat}

/-- The outpoint of the output `i`. -/
def madePoint (tx : Tx) (i : Nat) : OutPoint := ⟨tx.txid, UInt32.ofNat i⟩

/-- The coin of an output of a transaction in the block at `height`. -/
def madeCoin (tx : Tx) (height : Nat) (x : TxOut) : Coin := ⟨x, tx.blockProvenance height⟩

/-- The set with the coins of the first `i` outputs. -/
def putFirst (coins : UtxoSet) (tx : Tx) (height i : Nat) : UtxoSet :=
  coins.create (((tx.body.creates.map fun entry =>
    (entry.1, madeCoin tx height entry.2)).take i).filter fun entry => entry.2.isSpendable)

/-- One more output. -/
theorem putFirst_next (lt : i < tx.body.outputs.val.length) :
    putFirst coins tx height (i + 1) = putCoin (putFirst coins tx height i) (madePoint tx i)
      (madeCoin tx height tx.body.outputs.val[i]) := by
  have size : i < (tx.body.creates.map fun entry =>
      (entry.1, madeCoin tx height entry.2)).length := by
    simpa [TxBody.creates] using lt
  have entry : (tx.body.creates.map fun entry =>
      (entry.1, madeCoin tx height entry.2))[i] =
      (madePoint tx i, madeCoin tx height tx.body.outputs.val[i]) := by
    simp [TxBody.creates, madePoint, Tx.txid]
  unfold putFirst putCoin
  rw [List.take_succ_eq_append_getElem size, entry, List.filter_append, UtxoSet.create,
    List.foldl_append, ← UtxoSet.create, List.filter_singleton]
  cases (madeCoin tx height tx.body.outputs.val[i]).isSpendable <;> rfl

/-- No outputs. -/
theorem putFirst_zero : putFirst coins tx height 0 = coins := rfl

/-- All outputs. -/
theorem putFirst_all : putFirst coins tx height tx.body.outputs.val.length =
    coins.create ((tx.body.creates.map fun entry =>
      (entry.1, (⟨entry.2, tx.blockProvenance height⟩ : Coin))).filter
        fun entry => entry.2.isSpendable) := by
  unfold putFirst
  rw [List.take_of_length_le (by simp [TxBody.creates])]
  rfl

/-- The outpoints of later outputs. -/
theorem putFirst_later (count : tx.body.outputs.val.length ≤ 2 ^ 32) (le : i ≤ j)
    (lt : j < tx.body.outputs.val.length) :
    (putFirst coins tx height i).lookup (madePoint tx j) = coins.lookup (madePoint tx j) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [putFirst_next (by omega), putCoin]
    have other : madePoint tx j ≠ madePoint tx i := fun eq => by
      have := congrArg (UInt32.toNat ·.vout) eq
      simp only [madePoint, UInt32.toNat_ofNat'] at this
      omega
    split
    · rw [Finmap.lookup_insert_of_ne _ other, ih (by omega)]
    · exact ih (by omega)

end BtcLean.Impl.ISA.RV64.Chain
