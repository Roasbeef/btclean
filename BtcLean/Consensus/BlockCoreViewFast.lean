import BtcLean.Consensus.BlockCoreView
import BtcLean.Chainstate.CoinMap
/-!
  # Core's running view of a block over a hash map

  Three functions thread Core's coin set through a block's transactions:
  `UtxoSet.blockSpentCoinsCore?` (the coins each transaction spends),
  `UtxoSet.checkBlockInputsCore` (the input checks) and
  `UtxoSet.applyTxsCore` (the successor's set). Each applies
  `UtxoSet.applyCore` once per transaction, and every insert into a
  `Finmap` walks the whole set, so a block of a few thousand transactions
  spending a few thousand coins costs tens of seconds in each of them.

  This module runs the same folds over `CoinMap`, a hash map, with the
  per-transaction lookups done on the small set `CoinMap.restrict` builds
  from the transaction's own spends. Each fast function converts the
  `UtxoSet` into a `CoinMap` once, through `Finmap.liftOn`, runs the fold
  there, and is proved equal to the specification's function. The `csimp`
  attributes make compiled code that calls the specification's functions,
  or the rule `blockInputsCoreRule`, run the fast ones instead.
  `Consensus/ChainState.lean` imports this module, so `ChainState.successor`
  and `connectBlockVerdict` use them. No definition or proof about the
  specification's functions changes.

  Checked claims:

  * `Tx.spentCoins?_congr`, `Tx.inputCoins?_congr`, `Tx.checkInputs_congr`:
    a transaction's coin lookups and input checks give the same answer on
    two sets that agree at the outpoints it spends.
  * `TxBody.creates_eq_createsFast`: a transaction's created outputs equal
    their form with the txid computed once, which compiled code runs.
  * `CoinMap.toUtxoSet_applyCore`: Core's action on the map abstracts to
    Core's action on the abstraction.
  * `CoinMap.toUtxoSet_ofEntries`: the map built from an association
    list's entries abstracts to that list's `Finmap`.
  * `UtxoSet.blockSpentCoinsCore?_eq_fast`,
    `UtxoSet.checkBlockInputsCore_eq_fast`, `UtxoSet.applyTxsCore_eq_fast`,
    `Consensus.blockInputsCoreRule_eq_fast`: each specification function or
    rule equals its fast form.
-/

namespace BtcLean

open Consensus

/-! ## Congruence of a transaction's lookups -/

/-- A transaction's spent coins are the same in two sets that agree at the
outpoints it spends. -/
theorem Tx.spentCoins?_congr {tx : Tx} {u v : UtxoSet}
    (h : ∀ o ∈ tx.body.spends, u.lookup o = v.lookup o) :
    tx.spentCoins? u = tx.spentCoins? v := by
  unfold Tx.spentCoins?
  generalize tx.body.spends = outpoints at h
  induction outpoints with
  | nil => rfl
  | cons o os ih =>
    simp only [List.mapM_cons, h o List.mem_cons_self,
      ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')]

/-- The coins `ConnectBlock` looks up for a transaction are the same in two
sets that agree at the outpoints it spends. -/
theorem Tx.inputCoins?_congr {tx : Tx} {u v : UtxoSet}
    (h : ∀ o ∈ tx.body.spends, u.lookup o = v.lookup o) :
    tx.inputCoins? u = tx.inputCoins? v := by
  unfold Tx.inputCoins?
  rw [Tx.spentCoins?_congr h]

/-- Two predicates that agree on the members of a list agree on whether all
of them hold. -/
private theorem all_congr_of_mem {l : List OutPoint} {p q : OutPoint → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q :=
  Bool.eq_iff_iff.mpr (by
    simp only [List.all_eq_true]
    exact forall₂_congr fun a ha => by rw [h a ha])

/-- The five `CheckTxInputs` checks of a transaction give the same answer on
two sets that agree at the outpoints it spends. -/
theorem Tx.checkInputs_congr {tx : Tx} {u v : UtxoSet} (height : Nat)
    (h : ∀ o ∈ tx.body.spends, u.lookup o = v.lookup o) :
    tx.checkInputs u height = tx.checkInputs v height := by
  have hvalues : tx.body.spends.map u.valueAt = tx.body.spends.map v.valueAt :=
    List.map_congr_left fun o ho => by rw [UtxoSet.valueAt, UtxoSet.valueAt, h o ho]
  have hpresent := all_congr_of_mem (p := fun o => (u.lookup o).isSome)
    (q := fun o => (v.lookup o).isSome) fun o ho => by rw [h o ho]
  have hmature := all_congr_of_mem
    (p := fun o => ((u.lookup o).map (·.isMature height)).getD true)
    (q := fun o => ((v.lookup o).map (·.isMature height)).getD true) fun o ho => by rw [h o ho]
  unfold Tx.checkInputs
  rw [hvalues, hpresent, hmature]

/-! ## A transaction's created outputs -/

/-- `TxBody.creates` with the txid computed once, before the outputs are
keyed by it. -/
def TxBody.createsFast (body : TxBody) : List (OutPoint × TxOut) :=
  let txid := body.txid
  body.outputs.val.zipIdx.map fun entry => (⟨txid, UInt32.ofNat entry.2⟩, entry.1)

/-- The created outputs equal their form with the txid computed once. As
compiled, `TxBody.creates` evaluates the txid again for every output. -/
@[csimp] theorem TxBody.creates_eq_createsFast : @TxBody.creates = @TxBody.createsFast := rfl

namespace CoinMap

/-! ## Core's action on the map -/

/-- Erase every listed outpoint from the map. -/
def spend (coins : CoinMap) (outpoints : List OutPoint) : CoinMap :=
  outpoints.foldl (fun m o => m.erase o) coins

/-- Insert every listed coin into the map, a later entry replacing an
earlier one at the same outpoint. -/
def create (coins : CoinMap) (entries : List (OutPoint × Coin)) : CoinMap :=
  entries.foldl (fun m entry => m.insert entry.1 entry.2) coins

/-- Core's action of a transaction on the map: erase what it spends, then
insert, stamped with the provenance, the created outputs whose
scriptPubKey is spendable. -/
def applyCore (coins : CoinMap) (provenance : Provenance) (body : TxBody) : CoinMap :=
  (coins.spend body.spends).create
    ((body.creates.map fun entry => (entry.1, (⟨entry.2, provenance⟩ : Coin))).filter
      fun entry => entry.2.isSpendable)

/-- Erasing an outpoint from the map erases it from the abstraction. -/
theorem toUtxoSet_erase (coins : CoinMap) (o : OutPoint) :
    toUtxoSet (coins.erase o) = coins.toUtxoSet.erase o :=
  Finmap.ext_lookup fun x => by
    by_cases h : x = o
    · subst h
      simp
    · simp [Finmap.lookup_erase_ne h, Std.HashMap.getElem?_erase, Ne.symm h]

/-- Inserting a coin into the map inserts it into the abstraction. -/
theorem toUtxoSet_insert (coins : CoinMap) (o : OutPoint) (coin : Coin) :
    toUtxoSet (coins.insert o coin) = coins.toUtxoSet.insert o coin :=
  Finmap.ext_lookup fun x => by
    by_cases h : x = o
    · subst h
      simp
    · simp [Finmap.lookup_insert_of_ne _ h, Std.HashMap.getElem?_insert, Ne.symm h]

/-- Spending outpoints from the map spends them from the abstraction. -/
theorem toUtxoSet_spend : ∀ (coins : CoinMap) (outpoints : List OutPoint),
    (coins.spend outpoints).toUtxoSet = coins.toUtxoSet.spend outpoints
  | _, [] => rfl
  | coins, o :: os => by
    change toUtxoSet (spend (coins.erase o) os) = UtxoSet.spend (coins.toUtxoSet.erase o) os
    rw [toUtxoSet_spend, toUtxoSet_erase]

/-- Creating coins in the map creates them in the abstraction. -/
theorem toUtxoSet_create : ∀ (coins : CoinMap) (entries : List (OutPoint × Coin)),
    (coins.create entries).toUtxoSet = coins.toUtxoSet.create entries
  | _, [] => rfl
  | coins, entry :: rest => by
    change toUtxoSet (create (coins.insert entry.1 entry.2) rest)
      = UtxoSet.create (coins.toUtxoSet.insert entry.1 entry.2) rest
    rw [toUtxoSet_create, toUtxoSet_insert]

/-- Core's action of a transaction on the map abstracts to Core's action on
the abstraction. -/
theorem toUtxoSet_applyCore (coins : CoinMap) (provenance : Provenance) (body : TxBody) :
    (coins.applyCore provenance body).toUtxoSet = coins.toUtxoSet.applyCore provenance body := by
  rw [applyCore, UtxoSet.applyCore, toUtxoSet_create, toUtxoSet_spend]

/-! ## The block folds over the map -/

/-- The small set a transaction's lookups read: the map's coins at the
outpoints it spends. -/
abbrev spentView (coins : CoinMap) (tx : Tx) : UtxoSet := coins.restrict tx.body.spends

/-- The small set agrees with the abstraction at every outpoint the
transaction spends. -/
theorem lookup_spentView (coins : CoinMap) (tx : Tx) :
    ∀ o ∈ tx.body.spends, (coins.spentView tx).lookup o = coins.toUtxoSet.lookup o :=
  fun o ho => by simp [lookup_restrict, ho]

/-- Core's coin lists of a list of transactions, threading the map. -/
def blockSpentCoinsCore? (coins : CoinMap) (height : Nat) :
    List Tx → Option (List (List Coin))
  | [] => some []
  | tx :: txs =>
    (tx.inputCoins? (coins.spentView tx)).bind fun spent =>
      ((coins.applyCore (tx.blockProvenance height) tx.body).blockSpentCoinsCore? height
        txs).map (spent :: ·)

/-- The input checks of a list of transactions, threading the map. -/
def checkBlockInputsCore (coins : CoinMap) (height : Nat) : List Tx → Bool
  | [] => true
  | tx :: txs =>
    (decide tx.Coinbase || tx.checkInputs (coins.spentView tx) height)
      && (coins.applyCore (tx.blockProvenance height) tx.body).checkBlockInputsCore height txs

/-- Core's fold of a list of transactions over the map. -/
def applyTxsCore (coins : CoinMap) (height : Nat) (txs : List Tx) : CoinMap :=
  txs.foldl (fun m tx => m.applyCore (tx.blockProvenance height) tx.body) coins

/-- The map's coin lists are the abstraction's. -/
theorem blockSpentCoinsCore?_eq {height : Nat} : ∀ (coins : CoinMap) (txs : List Tx),
    coins.blockSpentCoinsCore? height txs = coins.toUtxoSet.blockSpentCoinsCore? height txs
  | _, [] => rfl
  | coins, tx :: txs => by
    rw [blockSpentCoinsCore?, UtxoSet.blockSpentCoinsCore?_cons,
      Tx.inputCoins?_congr (coins.lookup_spentView tx), blockSpentCoinsCore?_eq,
      toUtxoSet_applyCore]

/-- The map's input checks are the abstraction's. -/
theorem checkBlockInputsCore_eq {height : Nat} : ∀ (coins : CoinMap) (txs : List Tx),
    coins.checkBlockInputsCore height txs = coins.toUtxoSet.checkBlockInputsCore height txs
  | _, [] => rfl
  | coins, tx :: txs => by
    rw [checkBlockInputsCore, UtxoSet.checkBlockInputsCore,
      Tx.checkInputs_congr height (coins.lookup_spentView tx), checkBlockInputsCore_eq,
      toUtxoSet_applyCore]

/-- Core's fold over the map abstracts to Core's fold over the
abstraction. -/
theorem toUtxoSet_applyTxsCore {height : Nat} : ∀ (coins : CoinMap) (txs : List Tx),
    (coins.applyTxsCore height txs).toUtxoSet = coins.toUtxoSet.applyTxsCore height txs
  | _, [] => rfl
  | coins, tx :: txs => by
    change toUtxoSet ((coins.applyCore (tx.blockProvenance height) tx.body).applyTxsCore height
        txs)
      = (coins.toUtxoSet.applyCore (tx.blockProvenance height) tx.body).applyTxsCore height txs
    rw [toUtxoSet_applyTxsCore, toUtxoSet_applyCore]

/-! ## From a `UtxoSet` to a map -/

/-- The map holding the entries of a list, a later entry replacing an
earlier one at the same outpoint. -/
def ofEntries (entries : List (Sigma fun _ : OutPoint => Coin)) : CoinMap :=
  entries.foldl (fun m entry => m.insert entry.1 entry.2) ∅

/-- Inserting the entries of a list with distinct keys into a map gives, at
each outpoint, the list's entry there, or else the map's. -/
theorem getElem?_foldl_insert (o : OutPoint) :
    ∀ (entries : List (Sigma fun _ : OutPoint => Coin)) (coins : CoinMap),
      entries.NodupKeys →
      (entries.foldl (fun m entry => m.insert entry.1 entry.2) coins)[o]?
        = (entries.dlookup o).or coins[o]?
  | [], coins, _ => by simp
  | ⟨a, b⟩ :: rest, coins, h => by
    rw [List.nodupKeys_cons] at h
    rw [List.foldl_cons, getElem?_foldl_insert o rest _ h.2]
    by_cases hoa : o = a
    · subst hoa
      simp [List.dlookup_cons_eq, List.dlookup_eq_none.mpr h.1]
    · simp [List.dlookup_cons_ne rest (⟨a, b⟩ : Sigma fun _ : OutPoint => Coin) hoa,
        Std.HashMap.getElem?_insert, Ne.symm hoa]

/-- The map built from an association list's entries abstracts to that
list's `Finmap`. -/
theorem toUtxoSet_ofEntries (l : AList fun _ : OutPoint => Coin) :
    (ofEntries l.entries).toUtxoSet = l.toFinmap :=
  Finmap.ext_lookup fun o => by
    rw [lookup_toUtxoSet, ofEntries, getElem?_foldl_insert o _ _ l.nodupKeys,
      Finmap.lookup_toFinmap, AList.lookup]
    simp

end CoinMap

/-! ## The fast forms and the `csimp` lemmas -/

/-- `UtxoSet.blockSpentCoinsCore?` computed over a hash map. -/
def UtxoSet.blockSpentCoinsCoreFast? (utxos : UtxoSet) (height : Nat) (txs : List Tx) :
    Option (List (List Coin)) :=
  utxos.liftOn (fun l => (CoinMap.ofEntries l.entries).blockSpentCoinsCore? height txs)
    fun a b hab => by
      rw [CoinMap.blockSpentCoinsCore?_eq, CoinMap.blockSpentCoinsCore?_eq,
        CoinMap.toUtxoSet_ofEntries, CoinMap.toUtxoSet_ofEntries, AList.toFinmap_eq.mpr hab]

/-- `UtxoSet.checkBlockInputsCore` computed over a hash map. -/
def UtxoSet.checkBlockInputsCoreFast (utxos : UtxoSet) (height : Nat) (txs : List Tx) : Bool :=
  utxos.liftOn (fun l => (CoinMap.ofEntries l.entries).checkBlockInputsCore height txs)
    fun a b hab => by
      rw [CoinMap.checkBlockInputsCore_eq, CoinMap.checkBlockInputsCore_eq,
        CoinMap.toUtxoSet_ofEntries, CoinMap.toUtxoSet_ofEntries, AList.toFinmap_eq.mpr hab]

/-- `UtxoSet.applyTxsCore` computed over a hash map. -/
def UtxoSet.applyTxsCoreFast (utxos : UtxoSet) (height : Nat) (txs : List Tx) : UtxoSet :=
  utxos.liftOn (fun l => ((CoinMap.ofEntries l.entries).applyTxsCore height txs).toUtxoSet)
    fun a b hab => by
      rw [CoinMap.toUtxoSet_applyTxsCore, CoinMap.toUtxoSet_applyTxsCore,
        CoinMap.toUtxoSet_ofEntries, CoinMap.toUtxoSet_ofEntries, AList.toFinmap_eq.mpr hab]

/-- Core's coin lists equal their hash-map form on every input. -/
@[csimp] theorem UtxoSet.blockSpentCoinsCore?_eq_fast :
    @UtxoSet.blockSpentCoinsCore? = @UtxoSet.blockSpentCoinsCoreFast? := by
  funext utxos height txs
  induction utxos using Finmap.induction_on with
  | H l =>
    rw [blockSpentCoinsCoreFast?, Finmap.liftOn_toFinmap, CoinMap.blockSpentCoinsCore?_eq,
      CoinMap.toUtxoSet_ofEntries]

/-- The input checks equal their hash-map form on every input. -/
@[csimp] theorem UtxoSet.checkBlockInputsCore_eq_fast :
    @UtxoSet.checkBlockInputsCore = @UtxoSet.checkBlockInputsCoreFast := by
  funext utxos height txs
  induction utxos using Finmap.induction_on with
  | H l =>
    rw [checkBlockInputsCoreFast, Finmap.liftOn_toFinmap, CoinMap.checkBlockInputsCore_eq,
      CoinMap.toUtxoSet_ofEntries]

/-- Core's fold equals its hash-map form on every input. -/
@[csimp] theorem UtxoSet.applyTxsCore_eq_fast :
    @UtxoSet.applyTxsCore = @UtxoSet.applyTxsCoreFast := by
  funext utxos height txs
  induction utxos using Finmap.induction_on with
  | H l =>
    rw [applyTxsCoreFast, Finmap.liftOn_toFinmap, CoinMap.toUtxoSet_applyTxsCore,
      CoinMap.toUtxoSet_ofEntries]

namespace Consensus

/-- `blockInputsCoreRule` with its check run over a hash map. -/
def blockInputsCoreRuleFast (height : Nat) : Rule (UtxoSet × Block) where
  Holds input := BlockInputsValidCore input.1 height input.2.txs.val
  check input := input.1.checkBlockInputsCoreFast height input.2.txs.val
  check_iff input := by
    rw [← UtxoSet.checkBlockInputsCore_eq_fast]
    exact UtxoSet.checkBlockInputsCore_iff

/-- The input rule equals its hash-map form at every height. The rule's
check was compiled with its own module, before the `csimp` lemma for
`checkBlockInputsCore` exists, so the rule itself is replaced. -/
@[csimp] theorem blockInputsCoreRule_eq_fast :
    @blockInputsCoreRule = @blockInputsCoreRuleFast := by
  funext height
  exact Rule.ext fun _ => Iff.rfl

end Consensus

end BtcLean
