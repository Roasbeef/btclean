import BtcLean.Chainstate.Apply
/-!
  # Unspendable outputs never enter Core's coin set

  Bitcoin Core v28.0's `CCoinsViewCache::AddCoin` returns without adding
  anything when the output's scriptPubKey `IsUnspendable()`
  (`src/coins.cpp:72`): when it is nonempty and its first byte is
  `OP_RETURN` (`0x6a`), or when it is longer than `MAX_SCRIPT_SIZE`, 10,000
  bytes (`src/script/script.h:560-563`). The tree's uniform action
  `UtxoSet.apply` inserts every output. This module adds Core's action,
  `UtxoSet.applyCore`, which inserts only the outputs whose scriptPubKey is
  spendable, and relates the two without changing `apply`.

  The relation is `UtxoSet.FilteredOf core tree`: at every outpoint, `core`
  holds the coin `tree` holds if that coin's scriptPubKey is spendable, and
  nothing otherwise. Both empty sets are related, and applying a transaction
  to each preserves the relation when the transaction's created outpoints
  are distinct (at most `2 ^ 32` outputs) and fresh after its spends. The
  freshness hypothesis is needed: when an unspendable output would replace
  an unspent coin, `apply` replaces it and Core keeps the old coin.

  That the difference is harmless for spends is in
  `Script/Spend/Unspendable.lean`: a spend of an output whose scriptPubKey
  is unspendable fails `scriptCheck` under every flag set.

  Checked claims:

  * `Script.isUnspendable_iff`: a script is unspendable exactly when its
    first byte is `0x6a` or it is longer than 10,000 bytes.
  * `UtxoSet.filteredOf_empty`: the empty set is the filtered empty set.
  * `UtxoSet.FilteredOf.lookup_of_spendable`,
    `UtxoSet.FilteredOf.lookup_of_unspendable`: in related sets, lookups
    agree at every outpoint whose coin in the tree is spendable, and Core's
    set holds nothing where the tree's coin is unspendable.
  * `UtxoSet.FilteredOf.spend`: spending the same outpoints preserves the
    relation.
  * `UtxoSet.FilteredOf.apply`: applying a transaction with distinct, fresh
    created outpoints with Core's action and with the tree's action
    preserves the relation.
  * `UtxoSet.filteredOf_self_iff`: a set is related to itself exactly when
    every coin it holds is spendable.
  * `UtxoSet.FilteredOf.self_applyCore`: Core's action keeps a set that
    holds only spendable coins that way, with no freshness hypothesis.
-/

namespace BtcLean

/-- The largest scriptPubKey Core's coin set accepts, in bytes
(`MAX_SCRIPT_SIZE`, `src/script/script.h:39`). -/
def Script.maxScriptSize : Nat := 10000

/-- Core's `CScript::IsUnspendable` (`script.h:560-563`): the script is
nonempty and begins with `OP_RETURN`, or is longer than
`Script.maxScriptSize`. -/
def Script.isUnspendable (script : Script) : Bool :=
  script.code.val.head? == some 0x6a || decide (Script.maxScriptSize < script.code.val.length)

/-- A script is unspendable exactly when its first byte is `0x6a` or it is
longer than 10,000 bytes. -/
theorem Script.isUnspendable_iff (script : Script) :
    script.isUnspendable = true ↔
      script.code.val.head? = some 0x6a ∨ 10000 < script.code.val.length := by
  simp only [isUnspendable, maxScriptSize, Bool.or_eq_true, beq_iff_eq]
  exact or_congr Iff.rfl decide_eq_true_iff

/-- Whether a coin's scriptPubKey is spendable, the condition under which
Core's `AddCoin` adds it. -/
def Coin.isSpendable (coin : Coin) : Bool := !coin.output.scriptPubKey.isUnspendable

/-- Core's action of a transaction on its coin set: erase what it spends,
then insert, stamped with the provenance, only the created outputs whose
scriptPubKey is spendable (`AddCoin`, `coins.cpp:72`). -/
def UtxoSet.applyCore (utxos : UtxoSet) (provenance : Provenance) (body : TxBody) : UtxoSet :=
  (utxos.spend body.spends).create
    ((body.creates.map fun entry => (entry.1, (⟨entry.2, provenance⟩ : Coin))).filter
      fun entry => entry.2.isSpendable)

/-- `core` is `tree` with the coins of unspendable scriptPubKey removed: at
every outpoint, `core` holds the coin `tree` holds when it is spendable, and
nothing otherwise. -/
def UtxoSet.FilteredOf (core tree : UtxoSet) : Prop :=
  ∀ o, core.lookup o = (tree.lookup o).filter Coin.isSpendable

/-- The empty set is the filtered empty set. -/
theorem UtxoSet.filteredOf_empty : UtxoSet.FilteredOf ∅ ∅ := fun _ => rfl

/-- In related sets, where the tree holds a spendable coin, Core's set holds
the same coin. -/
theorem UtxoSet.FilteredOf.lookup_of_spendable {core tree : UtxoSet}
    (h : UtxoSet.FilteredOf core tree) {o : OutPoint} {coin : Coin}
    (hlookup : tree.lookup o = some coin) (hspendable : coin.isSpendable = true) :
    core.lookup o = some coin := by
  rw [h o, hlookup, Option.filter_some_pos hspendable]

/-- In related sets, where the tree holds a coin with an unspendable
scriptPubKey, Core's set holds nothing. -/
theorem UtxoSet.FilteredOf.lookup_of_unspendable {core tree : UtxoSet}
    (h : UtxoSet.FilteredOf core tree) {o : OutPoint} {coin : Coin}
    (hlookup : tree.lookup o = some coin) (hunspendable : coin.isSpendable = false) :
    core.lookup o = none := by
  rw [h o, hlookup, Option.filter_some_neg hunspendable]

/-- Spending the same outpoints from related sets gives related sets. -/
theorem UtxoSet.FilteredOf.spend {core tree : UtxoSet} (h : UtxoSet.FilteredOf core tree)
    (outpoints : List OutPoint) :
    UtxoSet.FilteredOf (core.spend outpoints) (tree.spend outpoints) := by
  intro o
  by_cases ho : o ∈ outpoints
  · rw [lookup_spend_of_mem ho, lookup_spend_of_mem ho]
    rfl
  · rw [lookup_spend_of_notMem ho, lookup_spend_of_notMem ho]
    exact h o

/-- Applying a transaction with at most `2 ^ 32` outputs whose created
outpoints the tree does not hold after the spends, with Core's action to
`core` and with the tree's action to `tree`, preserves the relation. -/
theorem UtxoSet.FilteredOf.apply {core tree : UtxoSet} (h : UtxoSet.FilteredOf core tree)
    (provenance : Provenance) {body : TxBody} (houtputs : body.outputs.val.length ≤ 2 ^ 32)
    (hfresh : ∀ o ∈ body.creates.map Prod.fst, o ∉ tree.spend body.spends) :
    UtxoSet.FilteredOf (core.applyCore provenance body) (tree.apply provenance body) := by
  intro o
  have hspend := h.spend body.spends
  set stamped := body.creates.map fun entry => (entry.1, (⟨entry.2, provenance⟩ : Coin))
    with hstamped
  have hkeys : (stamped.map Prod.fst).Nodup := by
    rw [hstamped, TxBody.creates_stamped_keys]
    exact body.creates_keys_nodup houtputs
  have hfilterKeys : ((stamped.filter fun entry => entry.2.isSpendable).map Prod.fst).Nodup :=
    (List.filter_sublist (l := stamped)).map Prod.fst |>.nodup hkeys
  change ((core.spend body.spends).create
      (stamped.filter fun entry => entry.2.isSpendable)).lookup o =
    (((tree.spend body.spends).create stamped).lookup o).filter Coin.isSpendable
  by_cases hmem : o ∈ stamped.map Prod.fst
  · obtain ⟨⟨o', coin⟩, hentry, rfl⟩ := List.mem_map.mp hmem
    rw [lookup_create_of_mem hkeys hentry]
    cases hc : coin.isSpendable with
    | true =>
      rw [lookup_create_of_mem hfilterKeys (List.mem_filter.mpr ⟨hentry, hc⟩),
        Option.filter_some_pos hc]
    | false =>
      have hnot : o' ∉ (stamped.filter fun entry => entry.2.isSpendable).map Prod.fst := by
        intro hin
        obtain ⟨⟨o'', coin'⟩, hentry', heq⟩ := List.mem_map.mp hin
        simp only at heq
        subst heq
        obtain ⟨hentry'', hc'⟩ := List.mem_filter.mp hentry'
        have := List.inj_on_of_nodup_map hkeys hentry'' hentry rfl
        simp only [Prod.mk.injEq] at this
        rw [this.2] at hc'
        simp [hc] at hc'
      have hgone : o' ∉ tree.spend body.spends := by
        rw [hstamped, TxBody.creates_stamped_keys] at hmem
        exact hfresh o' hmem
      rw [lookup_create_of_notMem hnot, hspend o', Finmap.lookup_eq_none.mpr hgone,
        Option.filter_some_neg hc]
      rfl
  · have hnot : o ∉ (stamped.filter fun entry => entry.2.isSpendable).map Prod.fst :=
      fun hin => hmem ((List.filter_sublist (l := stamped)).map Prod.fst |>.subset hin)
    rw [lookup_create_of_notMem hnot, lookup_create_of_notMem hmem]
    exact hspend o

/-! ## Sets without unspendable coins -/

/-- A set is related to itself exactly when every coin it holds has a
spendable scriptPubKey. -/
theorem UtxoSet.filteredOf_self_iff {utxos : UtxoSet} :
    UtxoSet.FilteredOf utxos utxos ↔
      ∀ o coin, utxos.lookup o = some coin → coin.isSpendable = true := by
  constructor
  · intro h o coin hlookup
    have ho := h o
    rw [hlookup] at ho
    cases hc : coin.isSpendable with
    | true => rfl
    | false =>
      rw [Option.filter_some_neg hc] at ho
      cases ho
  · intro h o
    cases hlookup : utxos.lookup o with
    | none => rfl
    | some coin => rw [Option.filter_some_pos (h o coin hlookup)]

/-- Core's action keeps a set related to itself: a set holding only
spendable coins still holds only spendable coins after Core's action of a
transaction. -/
theorem UtxoSet.FilteredOf.self_applyCore {utxos : UtxoSet}
    (h : UtxoSet.FilteredOf utxos utxos) (provenance : Provenance) (body : TxBody) :
    UtxoSet.FilteredOf (utxos.applyCore provenance body) (utxos.applyCore provenance body) := by
  rw [filteredOf_self_iff] at h ⊢
  have hspend : ∀ o coin, (utxos.spend body.spends).lookup o = some coin →
      coin.isSpendable = true := by
    intro o coin hlookup
    by_cases ho : o ∈ body.spends
    · rw [lookup_spend_of_mem ho] at hlookup
      cases hlookup
    · rw [lookup_spend_of_notMem ho] at hlookup
      exact h o coin hlookup
  unfold applyCore
  generalize utxos.spend body.spends = base at hspend
  have hentries : ∀ entry ∈ (body.creates.map fun entry =>
      (entry.1, (⟨entry.2, provenance⟩ : Coin))).filter (fun entry => entry.2.isSpendable),
      entry.2.isSpendable = true := fun entry hentry => (List.mem_filter.mp hentry).2
  generalize ((body.creates.map fun entry =>
      (entry.1, (⟨entry.2, provenance⟩ : Coin))).filter fun entry => entry.2.isSpendable) =
    coins at hentries
  induction coins generalizing base with
  | nil => exact hspend
  | cons hd tl ih =>
    refine ih (base.insert hd.1 hd.2) (fun o coin hlookup => ?_)
      fun entry hentry => hentries entry (List.mem_cons_of_mem _ hentry)
    by_cases ho : o = hd.1
    · subst ho
      rw [Finmap.lookup_insert] at hlookup
      cases hlookup
      exact hentries hd List.mem_cons_self
    · rw [Finmap.lookup_insert_of_ne _ ho] at hlookup
      exact hspend o coin hlookup

end BtcLean
