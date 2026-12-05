import BtcLean.Chainstate.Apply
/-!
  # Value bounds for the uniform action without freshness

  `Chainstate/UtxoSet.lean` and `Chainstate/Apply.lean` prove exact
  accounting identities, and those need the created keys to be fresh and
  the spent outpoints to be present. This module proves the upper bounds
  that hold without either hypothesis. `Finmap.insert` replaces the coin at
  an occupied key, so an insert adds at most the inserted coin's value to
  the total; erasing an absent outpoint changes nothing and the value held
  there is zero, so a spend of distinct outpoints removes exactly the values
  held at them whether or not they are present.

  These bounds are what a supply argument needs: an upper bound on the
  total value after a block, from rules that do not mention overwriting
  (the BIP30 rule is not enforced at every height).

  Checked claims:

  * `UtxoSet.totalValue_insert_le`: inserting a coin adds at most its value
    to the total.
  * `UtxoSet.totalValue_create_le`: creating a list of coins adds at most
    the sum of their values to the total.
  * `UtxoSet.totalValue_spend_of_nodup`: spending distinct outpoints removes
    exactly the sum of the values held at them, present or not.
  * `UtxoSet.totalValue_apply_le`: applying a transaction whose spends are
    distinct gives a total that, plus the values held at the spent
    outpoints, is at most the old total plus the transaction's output
    values.
-/

namespace BtcLean

/-- Erasing an outpoint the set does not hold leaves the set unchanged. -/
theorem UtxoSet.erase_of_notMem {utxos : UtxoSet} {o : OutPoint} (h : o ∉ utxos) :
    utxos.erase o = utxos :=
  Finmap.ext_lookup fun x => by
    by_cases hx : x = o
    · subst hx
      rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr h]
    · rw [Finmap.lookup_erase_ne hx]

/-- The value held at an outpoint the set does not hold is zero. -/
theorem UtxoSet.valueAt_of_notMem {utxos : UtxoSet} {o : OutPoint} (h : o ∉ utxos) :
    utxos.valueAt o = 0 := by
  rw [valueAt, Finmap.lookup_eq_none.mpr h]
  rfl

/-- Inserting a coin at any key, occupied or not, gives a total at most the
coin's value plus the old total. -/
theorem UtxoSet.totalValue_insert_le (utxos : UtxoSet) (o : OutPoint) (c : Coin) :
    totalValue (utxos.insert o c) ≤ c.output.value.toNat + utxos.totalValue := by
  by_cases h : o ∈ utxos
  · have hsame : utxos.insert o c = (utxos.erase o).insert o c :=
      Finmap.ext_lookup fun x => by
        by_cases hx : x = o
        · subst hx
          rw [Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_insert_of_ne _ hx,
            Finmap.lookup_erase_ne hx]
    rw [hsame, totalValue_insert Finmap.notMem_erase_self]
    have := totalValue_erase h
    omega
  · rw [totalValue_insert h]

/-- Creating a list of keyed coins, with keys repeated or already present,
gives a total at most the old total plus the sum of the coins' values. -/
theorem UtxoSet.totalValue_create_le (utxos : UtxoSet) (coins : List (OutPoint × Coin)) :
    totalValue (utxos.create coins)
      ≤ utxos.totalValue + (coins.map fun e => e.2.output.value.toNat).sum := by
  induction coins generalizing utxos with
  | nil => simp [create]
  | cons hd tl ih =>
    change totalValue (create (utxos.insert hd.1 hd.2) tl) ≤ _
    have hrest := ih (utxos.insert hd.1 hd.2)
    have hone := totalValue_insert_le utxos hd.1 hd.2
    rw [List.map_cons, List.sum_cons]
    omega

/-- Spending a list of distinct outpoints, present or not, removes exactly
the sum of the values held at them from the total. -/
theorem UtxoSet.totalValue_spend_of_nodup {utxos : UtxoSet} {outpoints : List OutPoint}
    (hnodup : outpoints.Nodup) :
    totalValue (utxos.spend outpoints) + (outpoints.map utxos.valueAt).sum
      = utxos.totalValue := by
  induction outpoints generalizing utxos with
  | nil => simp [spend]
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    have hmap : tl.map utxos.valueAt = tl.map (valueAt (utxos.erase hd)) :=
      List.map_congr_left fun o ho =>
        (valueAt_erase_ne fun (heq : o = hd) => hnodup.1 (heq ▸ ho)).symm
    have hrest := ih (utxos := utxos.erase hd) hnodup.2
    change totalValue (spend (utxos.erase hd) tl) + _ = _
    rw [List.map_cons, List.sum_cons, hmap]
    by_cases hmem : hd ∈ utxos
    · have herase := totalValue_erase hmem
      omega
    · rw [valueAt_of_notMem hmem]
      rw [erase_of_notMem hmem] at hrest ⊢
      omega

/-- Applying a transaction whose spent outpoints are distinct gives a total
that, plus the values the set held at the spent outpoints, is at most the
old total plus the sum of the transaction's output values. No freshness or
presence hypothesis is needed. -/
theorem UtxoSet.totalValue_apply_le {utxos : UtxoSet} (provenance : Provenance)
    {body : TxBody} (hnodup : body.spends.Nodup) :
    totalValue (utxos.apply provenance body) + (body.spends.map utxos.valueAt).sum
      ≤ utxos.totalValue + (body.outputs.val.map fun output => output.value.toNat).sum := by
  have hspend := totalValue_spend_of_nodup (utxos := utxos) hnodup
  have hcreate := totalValue_create_le (utxos.spend body.spends)
    (body.creates.map fun entry => (entry.1, (⟨entry.2, provenance⟩ : Coin)))
  have hvals : ((body.creates.map fun entry =>
      (entry.1, (⟨entry.2, provenance⟩ : Coin))).map
        fun entry => entry.2.output.value.toNat)
      = body.outputs.val.map fun output => output.value.toNat := by
    rw [List.map_map, ← body.creates_values]
    rfl
  rw [hvals] at hcreate
  change totalValue ((utxos.spend body.spends).create
    (body.creates.map fun entry => (entry.1, ⟨entry.2, provenance⟩))) + _ ≤ _
  omega

end BtcLean
