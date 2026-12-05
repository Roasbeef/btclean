import BtcLean.Chainstate.Unspendable
/-!
  # Locality of the coin-set actions

  Spending, creating and Core's transaction action `UtxoSet.applyCore` act
  on each outpoint separately: what a set holds at an outpoint afterwards
  depends only on what it held at that outpoint before, and an outpoint the
  transaction neither spends nor creates is untouched. So two sets that
  agree at an outpoint still agree there after the same action.

  These facts let a block be checked against the small set of the coins at
  the outpoints it touches instead of the whole coin set
  (`Consensus/ConnectBlockFast.lean`).

  Checked claims:

  * `UtxoSet.lookup_spend_congr`: sets that agree at an outpoint agree
    there after spending the same list.
  * `UtxoSet.lookup_create_congr`: sets that agree at an outpoint agree
    there after creating the same list of coins.
  * `UtxoSet.lookup_applyCore_congr`: sets that agree at an outpoint agree
    there after Core's action of the same transaction.
  * `UtxoSet.lookup_applyCore_of_notMem`: Core's action of a transaction
    leaves lookup untouched at an outpoint the transaction neither spends
    nor creates.
-/

namespace BtcLean

/-- Two sets that hold the same entry at an outpoint hold the same entry
there after spending the same list of outpoints. -/
theorem UtxoSet.lookup_spend_congr {u v : UtxoSet} {o : OutPoint}
    (h : u.lookup o = v.lookup o) (outpoints : List OutPoint) :
    (u.spend outpoints).lookup o = (v.spend outpoints).lookup o := by
  by_cases hmem : o ∈ outpoints
  · rw [lookup_spend_of_mem hmem, lookup_spend_of_mem hmem]
  · rw [lookup_spend_of_notMem hmem, lookup_spend_of_notMem hmem, h]

/-- Two sets that hold the same entry at an outpoint hold the same entry
there after creating the same list of keyed coins. -/
theorem UtxoSet.lookup_create_congr {u v : UtxoSet} {o : OutPoint}
    (h : u.lookup o = v.lookup o) (coins : List (OutPoint × Coin)) :
    (u.create coins).lookup o = (v.create coins).lookup o := by
  induction coins generalizing u v with
  | nil => exact h
  | cons hd tl ih =>
    refine ih (u := u.insert hd.1 hd.2) (v := v.insert hd.1 hd.2) ?_
    by_cases heq : o = hd.1
    · subst heq
      rw [Finmap.lookup_insert, Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ heq, Finmap.lookup_insert_of_ne _ heq, h]

/-- Two sets that hold the same entry at an outpoint hold the same entry
there after Core's action of the same transaction. -/
theorem UtxoSet.lookup_applyCore_congr {u v : UtxoSet} {o : OutPoint}
    (h : u.lookup o = v.lookup o) (provenance : Provenance) (body : TxBody) :
    (u.applyCore provenance body).lookup o = (v.applyCore provenance body).lookup o :=
  lookup_create_congr (lookup_spend_congr h _) _

/-- Core's action of a transaction leaves lookup untouched at an outpoint the
transaction neither spends nor creates. -/
theorem UtxoSet.lookup_applyCore_of_notMem {u : UtxoSet} {provenance : Provenance}
    {body : TxBody} {o : OutPoint} (hspends : o ∉ body.spends)
    (hcreates : o ∉ body.creates.map Prod.fst) :
    (u.applyCore provenance body).lookup o = u.lookup o := by
  unfold applyCore
  rw [lookup_create_of_notMem, lookup_spend_of_notMem hspends]
  intro hmem
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨created, hcreated, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hentry).1
  exact hcreates (List.mem_map_of_mem hcreated)

end BtcLean
