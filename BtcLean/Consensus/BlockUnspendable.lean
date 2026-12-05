import BtcLean.Chainstate.Unspendable
import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Script.Spend.Unspendable
/-!
  # Core's block fold without unspendable outputs

  `UtxoSet.applyTxsCore` is Core's fold of a block's transactions over its
  coin set: `UtxoSet.applyCore` (`Chainstate/Unspendable.lean`) in place of
  `UtxoSet.apply`, with the same provenance stamps as
  `UtxoSet.applyTxs` (`Consensus/BlockSpentCoins.lean`), so outputs whose
  scriptPubKey is unspendable never enter the set (`AddCoin`,
  `src/coins.cpp:72`). Neither `apply` nor `applyTxs` is changed.

  The fold preserves `UtxoSet.FilteredOf` when every transaction's created
  outpoints are distinct and fresh in the running set after its spends;
  `Consensus/Bip30.lean` derives that freshness from the BIP30 condition and
  distinct txids (`createsNoUnspent_running_of_createsNoUnspent`).

  In related sets, a transaction whose inputs the tree's set finds either
  finds the same coins in Core's set, or one of those coins has an
  unspendable scriptPubKey, and then `scriptCheck` rejects that input under
  every flag set (`spentCoins?_filteredOf`). The sets stay related through
  a block only under the freshness hypothesis. Without it they can part in
  a way the script rule does not absorb: where BIP30 is not checked, a
  transaction with a repeated txid can recreate an unspent outpoint as an
  unspendable output. Core's `AddCoin` returns before its overwrite test
  (`coins.cpp:72` before `:80-82`) and keeps the old coin, while
  `UtxoSet.apply` replaces it, so a later spend of the outpoint in the same
  block can pass in Core and fail in the tree's script rule. The composed
  block rule `BlockConnects` therefore reads Core's running view directly,
  through `UtxoSet.blockSpentCoinsCore?` (`Consensus/BlockCoreView.lean`),
  where the relation between the two block computations is proved.

  Checked claims:

  * `UtxoSet.FilteredOf.applyTxs`: Core's fold and the tree's fold of the
    same transactions preserve the relation, given distinct created
    outpoints that are fresh in the running set after each transaction's
    spends.
  * `UtxoSet.filteredOf_applyTxs_empty`: from the empty set, Core's set
    after the transactions is the tree's set with the unspendable coins
    removed.
  * `UtxoSet.FilteredOf.self_applyTxsCore`: from a set holding only
    spendable coins, Core's fold gives a set holding only spendable coins.
  * `spentCoins?_filteredOf`: when the tree's set finds a transaction's
    coins, Core's related set finds the same coins, or `scriptCheck` rejects
    some input of the transaction with those coins under every flag set.
-/

namespace BtcLean

/-- Apply transactions in order with Core's action `UtxoSet.applyCore`, each
at `height` with its `Tx.blockProvenance`. -/
def UtxoSet.applyTxsCore (utxos : UtxoSet) (height : Nat) (txs : List Tx) : UtxoSet :=
  txs.foldl (fun view tx => view.applyCore (tx.blockProvenance height) tx.body) utxos

/-- Applying the same transactions with Core's fold to `core` and with the
tree's fold to `tree` preserves `FilteredOf`, when every transaction has at
most `2 ^ 32` outputs and creates no outpoint the tree's running set holds
after its spends. -/
theorem UtxoSet.FilteredOf.applyTxs {height : Nat} :
    ∀ {core tree : UtxoSet} {txs : List Tx}, UtxoSet.FilteredOf core tree →
      (∀ i (hi : i < txs.length), txs[i].body.outputs.val.length ≤ 2 ^ 32 ∧
        ∀ o ∈ txs[i].body.creates.map Prod.fst,
          o ∉ (tree.applyTxs height (txs.take i)).spend txs[i].body.spends) →
      UtxoSet.FilteredOf (core.applyTxsCore height txs) (tree.applyTxs height txs)
  | _, _, [], h, _ => h
  | core, tree, tx :: txs, h, hall => by
    have hfirst := hall 0 (by simp)
    have hnext := h.apply (tx.blockProvenance height) hfirst.1 hfirst.2
    exact UtxoSet.FilteredOf.applyTxs (txs := txs) hnext fun i hi =>
      hall (i + 1) (by simp only [List.length_cons]; omega)

/-- From the empty set, under the hypotheses of `FilteredOf.applyTxs`, Core's
set after the transactions is the tree's set with the coins of unspendable
scriptPubKey removed. -/
theorem UtxoSet.filteredOf_applyTxs_empty {height : Nat} {txs : List Tx}
    (hall : ∀ i (hi : i < txs.length), txs[i].body.outputs.val.length ≤ 2 ^ 32 ∧
      ∀ o ∈ txs[i].body.creates.map Prod.fst,
        o ∉ ((∅ : UtxoSet).applyTxs height (txs.take i)).spend txs[i].body.spends) :
    UtxoSet.FilteredOf ((∅ : UtxoSet).applyTxsCore height txs)
      ((∅ : UtxoSet).applyTxs height txs) :=
  UtxoSet.filteredOf_empty.applyTxs hall

/-- Core's fold keeps a set related to itself: from a set holding only
spendable coins, the set after the transactions holds only spendable
coins. -/
theorem UtxoSet.FilteredOf.self_applyTxsCore {height : Nat} :
    ∀ {utxos : UtxoSet} {txs : List Tx}, UtxoSet.FilteredOf utxos utxos →
      UtxoSet.FilteredOf (utxos.applyTxsCore height txs) (utxos.applyTxsCore height txs)
  | _, [], h => h
  | _, tx :: txs, h =>
    UtxoSet.FilteredOf.self_applyTxsCore (txs := txs)
      (h.self_applyCore (tx.blockProvenance height) tx.body)

open Script in
/-- When the tree's set finds a transaction's coins, Core's related set finds
the same coins, or some coin of the list has an unspendable scriptPubKey and
`scriptCheck` rejects that input with the list under every flag set. -/
theorem spentCoins?_filteredOf {core tree : UtxoSet} (h : UtxoSet.FilteredOf core tree)
    {tx : Tx} {coins : List Coin} (hcoins : tx.spentCoins? tree = some coins) :
    tx.spentCoins? core = some coins ∨
      ∃ i < coins.length, ∀ flags, scriptCheck flags coins i tx = false := by
  by_cases hall : ∀ coin ∈ coins, coin.isSpendable = true
  · left
    rw [Tx.spentCoins?_eq_some_iff] at hcoins ⊢
    generalize tx.body.inputs.val = inputs at hcoins ⊢
    induction hcoins with
    | nil => exact .nil
    | cons hhead _ ih =>
      exact .cons (h.lookup_of_spendable hhead (hall _ List.mem_cons_self))
        (ih fun c hc => hall c (List.mem_cons_of_mem _ hc))
  · right
    push Not at hall
    obtain ⟨coin, hmem, hunspendable⟩ := hall
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hcoin : coins[i]? = some coin := by rw [List.getElem?_eq_getElem hi, hget]
    have hbad : coin.output.scriptPubKey.isUnspendable = true := by
      simpa [Coin.isSpendable] using hunspendable
    exact ⟨i, hi, fun flags => scriptCheck_of_isUnspendable flags hcoin hbad⟩

end BtcLean
