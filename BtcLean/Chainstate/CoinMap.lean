import Std.Data.HashMap
import BtcLean.Chainstate.UtxoSet
/-!
  # An executable coin set

  `UtxoSet` is a `Finmap`, whose lookups, inserts and erases walk a list, so
  a chain state that keeps the whole coin set as a `UtxoSet` pays time
  linear in the set's size for each of them. `CoinMap` is the same map as a
  `Std.HashMap` keyed by outpoint, with constant expected time per
  operation. It is a transport for the specification, as `ByteArray` is for
  `List UInt8` in `Packed/`: `CoinMap.toUtxoSet` is the abstraction
  function, and every operation here is stated through what it does to
  lookups in the abstraction.

  A block reads and writes the coin set only at the outpoints it spends and
  creates. `CoinMap.restrict` copies the coins at a list of outpoints into a
  small `UtxoSet`, on which the specification's checker runs unchanged, and
  `CoinMap.writeBack` copies the small set's entries at those outpoints back
  into the map (`Consensus/ConnectBlockFast.lean`).

  Checked claims:

  * `CoinMap.lookup_toUtxoSet`: the abstraction holds at every outpoint
    exactly the map's entry there.
  * `CoinMap.toUtxoSet_empty`: the empty map abstracts to the empty set.
  * `CoinMap.lookup_restrict`: the restriction to a list of outpoints holds
    the map's entry at each listed outpoint and nothing elsewhere.
  * `CoinMap.getElem?_writeBack`: writing a set back at a list of outpoints
    gives a map holding the set's entry at each listed outpoint and the old
    map's entry elsewhere.
-/

namespace BtcLean

/-- The coin set as a hash map from outpoints to coins: the executable form
of `UtxoSet`, related to it by `CoinMap.toUtxoSet`. -/
abbrev CoinMap := Std.HashMap OutPoint Coin

/-- The entries of a map, as a list of dependent pairs, have distinct
keys. -/
theorem CoinMap.nodupKeys_toList (coins : CoinMap) :
    (coins.toList.map fun entry =>
      (⟨entry.1, entry.2⟩ : Sigma fun _ : OutPoint => Coin)).NodupKeys := by
  unfold List.NodupKeys List.keys
  rw [List.map_map]
  refine List.pairwise_map.mpr (coins.distinct_keys_toList.imp fun h heq => ?_)
  simp_all

/-- The abstraction function: the `UtxoSet` holding exactly the map's
entries. -/
def CoinMap.toUtxoSet (coins : CoinMap) : UtxoSet :=
  AList.toFinmap ⟨_, coins.nodupKeys_toList⟩

/-- The abstraction of a map holds at every outpoint exactly the map's entry
there. -/
@[simp] theorem CoinMap.lookup_toUtxoSet (coins : CoinMap) (o : OutPoint) :
    coins.toUtxoSet.lookup o = coins[o]? := by
  rw [toUtxoSet, Finmap.lookup_toFinmap]
  refine Option.ext fun coin => ?_
  rw [← Option.mem_def, AList.mem_lookup_iff, ← Std.HashMap.mem_toList_iff_getElem?_eq_some]
  simp only [List.mem_map]
  constructor
  · rintro ⟨entry, hentry, heq⟩
    cases heq
    exact hentry
  · exact fun h => ⟨_, h, rfl⟩

/-- The empty map abstracts to the empty set. -/
theorem CoinMap.toUtxoSet_empty : (∅ : CoinMap).toUtxoSet = ∅ :=
  Finmap.ext_lookup fun o => by simp

/-- One step of `CoinMap.restrict`: copy the map's entry at an outpoint into
the set, or erase the outpoint from the set when the map has none. -/
def CoinMap.restrictStep (coins : CoinMap) (acc : UtxoSet) (o : OutPoint) : UtxoSet :=
  match coins[o]? with
  | some coin => acc.insert o coin
  | none => acc.erase o

/-- The coins of the map at a list of outpoints, as a `UtxoSet`. -/
def CoinMap.restrict (coins : CoinMap) (keys : List OutPoint) : UtxoSet :=
  keys.foldl coins.restrictStep ∅

/-- After one step of `CoinMap.restrict` at `k`, the set holds the map's
entry at `k` and is unchanged elsewhere. -/
theorem CoinMap.lookup_restrictStep (coins : CoinMap) (acc : UtxoSet) (k o : OutPoint) :
    (coins.restrictStep acc k).lookup o = if o = k then coins[o]? else acc.lookup o := by
  unfold restrictStep
  split_ifs with heq
  · subst heq
    split <;> simp_all [Finmap.lookup_insert, Finmap.lookup_erase]
  · split
    · exact Finmap.lookup_insert_of_ne _ heq
    · exact Finmap.lookup_erase_ne heq

/-- Folding the steps of `CoinMap.restrict` over a list of outpoints from
any set gives a set holding the map's entry at each listed outpoint and the
starting set's entry elsewhere. -/
theorem CoinMap.lookup_foldl_restrictStep (coins : CoinMap) (o : OutPoint) :
    ∀ (keys : List OutPoint) (acc : UtxoSet),
      (keys.foldl coins.restrictStep acc).lookup o
        = if o ∈ keys then coins[o]? else acc.lookup o
  | [], acc => by simp
  | k :: keys, acc => by
    rw [List.foldl_cons, lookup_foldl_restrictStep coins o keys, lookup_restrictStep]
    by_cases hmem : o ∈ keys
    · simp [hmem]
    · by_cases heq : o = k <;> simp [hmem, heq]

/-- The restriction of a map to a list of outpoints holds the map's entry at
each listed outpoint and nothing elsewhere. -/
theorem CoinMap.lookup_restrict (coins : CoinMap) (keys : List OutPoint) (o : OutPoint) :
    (coins.restrict keys).lookup o = if o ∈ keys then coins[o]? else none := by
  rw [restrict, lookup_foldl_restrictStep]
  rfl

/-- One step of `CoinMap.writeBack`: copy the set's entry at an outpoint into
the map, or erase the outpoint from the map when the set has none. -/
def CoinMap.writeBackStep (utxos : UtxoSet) (coins : CoinMap) (o : OutPoint) : CoinMap :=
  match utxos.lookup o with
  | some coin => coins.insert o coin
  | none => coins.erase o

/-- The map with its entries at a list of outpoints replaced by the set's
entries there. -/
def CoinMap.writeBack (coins : CoinMap) (keys : List OutPoint) (utxos : UtxoSet) : CoinMap :=
  keys.foldl (writeBackStep utxos) coins

/-- After one step of `CoinMap.writeBack` at `k`, the map holds the set's
entry at `k` and is unchanged elsewhere. -/
theorem CoinMap.getElem?_writeBackStep (utxos : UtxoSet) (coins : CoinMap) (k o : OutPoint) :
    (writeBackStep utxos coins k)[o]? = if o = k then utxos.lookup o else coins[o]? := by
  unfold writeBackStep
  split_ifs with heq
  · subst heq
    split <;> simp_all
  · have hne : (k == o) = false := beq_eq_false_iff_ne.mpr (Ne.symm heq)
    split <;> simp [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, hne]

/-- Writing a set back into a map at a list of outpoints gives a map holding
the set's entry at each listed outpoint and the old map's entry
elsewhere. -/
theorem CoinMap.getElem?_writeBack (utxos : UtxoSet) (o : OutPoint) :
    ∀ (keys : List OutPoint) (coins : CoinMap),
      (coins.writeBack keys utxos)[o]? = if o ∈ keys then utxos.lookup o else coins[o]?
  | [], coins => by simp [writeBack]
  | k :: keys, coins => by
    rw [writeBack, List.foldl_cons, ← writeBack, getElem?_writeBack utxos o keys,
      getElem?_writeBackStep]
    by_cases hmem : o ∈ keys
    · simp [hmem]
    · by_cases heq : o = k <;> simp [hmem, heq]

end BtcLean
