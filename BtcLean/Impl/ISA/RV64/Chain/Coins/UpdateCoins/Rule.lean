import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Rule

/-!
# The coins that a transaction spends, one by one

`UpdateCoins` takes the coins of the inputs out of the set and then adds the coins of the
outputs. The rule is `UtxoSet.applyCore`.

Checked claims:

* `spendFirst_next`: one more input.
* `spendFirst_later`: the coins of later inputs are still there.
* `spendFirst_made`: an outpoint without a coin does not get one.
* `applyCore_plain`, `applyCore_coinbase`: the rule for both kinds of transactions.
* `spentCoins_all`: the list of all spent coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

variable {tx : Tx} {coins : UtxoSet} {height i j : Nat} {o : OutPoint}

/-- The set without the coins of the first `i` inputs. -/
def spendFirst (coins : UtxoSet) (tx : Tx) (i : Nat) : UtxoSet :=
  coins.spend (tx.body.spends.take i)

/-- The outpoint of an input. -/
theorem spends_at (lt : i < tx.body.inputs.val.length) :
    ∃ small : i < tx.body.spends.length, tx.body.spends[i] = tx.body.inputs.val[i].prevout := by
  refine ⟨by simpa [TxBody.spends] using lt, ?_⟩
  simp [TxBody.spends]

/-- One more input. -/
theorem spendFirst_next (lt : i < tx.body.inputs.val.length) :
    spendFirst coins tx (i + 1) =
      (spendFirst coins tx i).erase tx.body.inputs.val[i].prevout := by
  obtain ⟨small, eq⟩ := spends_at lt
  unfold spendFirst UtxoSet.spend
  rw [List.take_succ_eq_append_getElem small, List.foldl_append, eq]
  rfl

/-- The coins of later inputs are still there. -/
theorem spendFirst_later (once : tx.body.spends.Nodup) (le : i ≤ j)
    (lt : j < tx.body.inputs.val.length) :
    (spendFirst coins tx i).lookup tx.body.inputs.val[j].prevout =
      coins.lookup tx.body.inputs.val[j].prevout := by
  obtain ⟨small, eq⟩ := spends_at lt
  refine UtxoSet.lookup_spend_of_notMem fun mem => ?_
  obtain ⟨k, less, at_⟩ := List.getElem_of_mem mem
  rw [List.getElem_take, ← eq] at at_
  rw [List.length_take] at less
  have := (List.Nodup.getElem_inj_iff once).mp at_
  omega

/-- Spending never makes a coin. -/
theorem spendFirst_made (empty : coins.lookup o = none) :
    (spendFirst coins tx i).lookup o = none := by
  by_cases mem : o ∈ tx.body.spends.take i
  · exact UtxoSet.lookup_spend_of_mem mem
  · exact (UtxoSet.lookup_spend_of_notMem mem).trans empty

/-- The rule, in the order of the machine code. -/
theorem applyCore_plain : putFirst (spendFirst coins tx tx.body.inputs.val.length) tx height
    tx.body.outputs.val.length = coins.applyCore (tx.blockProvenance height) tx.body := by
  rw [putFirst_all, spendFirst, List.take_of_length_le (by simp [TxBody.spends])]
  rfl

/-- A coinbase spends an outpoint without a coin. -/
theorem applyCore_coinbase (none : ∀ o ∈ tx.body.spends, coins.lookup o = none) :
    putFirst coins tx height tx.body.outputs.val.length =
      coins.applyCore (tx.blockProvenance height) tx.body := by
  have same : coins.spend tx.body.spends = coins := by
    refine Finmap.ext_lookup fun o => ?_
    by_cases mem : o ∈ tx.body.spends
    · rw [UtxoSet.lookup_spend_of_mem mem, none o mem]
    · exact UtxoSet.lookup_spend_of_notMem mem
  rw [putFirst_all, UtxoSet.applyCore, same]

/-- The list of all spent coins. -/
theorem spentCoins_all {cs : List Coin} (size : cs.length = tx.body.inputs.val.length)
    (each : ∀ i, ∀ lt : i < tx.body.inputs.val.length,
      coins.lookup tx.body.inputs.val[i].prevout = some (cs[i]'(size ▸ lt))) :
    tx.spentCoins? coins = some cs := by
  have claim : ∀ (os : List OutPoint) (cs : List Coin), cs.length = os.length →
      (∀ i, ∀ lt : i < os.length, ∀ lt' : i < cs.length, coins.lookup os[i] = some cs[i]) →
      os.mapM coins.lookup = some cs := by
    intro os
    induction os with
    | nil =>
      intro cs size _
      obtain rfl := List.length_eq_zero_iff.mp size
      rfl
    | cons o os ih =>
      intro cs size each
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_length_pos (l := cs) (by simp at size; omega)
      rw [List.mapM_cons, show coins.lookup o = some c from each 0 (by simp) (by simp),
        ih cs (by simpa using size) fun i lt lt' => each (i + 1) (by simpa using lt)
          (by simpa using lt')]
      rfl
  refine claim _ _ (by simpa [TxBody.spends] using size) fun i lt lt' => ?_
  obtain ⟨_, eq⟩ := spends_at (tx := tx) (i := i) (by simpa [TxBody.spends] using lt)
  rw [eq]
  exact each i _

end BtcLean.Impl.ISA.RV64.Chain
