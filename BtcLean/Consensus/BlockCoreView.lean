import BtcLean.Consensus.BlockUnspendable
import BtcLean.Consensus.BlockInputs
import BtcLean.Consensus.SequenceLocks
/-!
  # The coins a block spends, read from Core's running view

  Bitcoin Core v28.0's `ConnectBlock` (`src/validation.cpp`) reads every
  transaction's inputs from its coins view and calls `UpdateCoins` after
  each transaction (`:2679`), so the view a transaction reads is the view
  before the block with the transactions before it applied by Core's own
  action. That action is `UtxoSet.applyCore` (`Chainstate/Unspendable.lean`):
  an output whose scriptPubKey is unspendable never enters the view
  (`AddCoin`, `src/coins.cpp:72`), and an unspendable output that would
  replace an unspent coin leaves the old coin in place, because `AddCoin`
  returns before its overwrite test (`coins.cpp:72` before `:80-82`).

  `UtxoSet.blockSpentCoins?` (`Consensus/BlockSpentCoins.lean`) threads the
  tree's uniform action `UtxoSet.apply` instead. This module adds the same
  computation over Core's action, `UtxoSet.blockSpentCoinsCore?`, and the
  input rule and supply bound over it, so a block rule built from them reads
  exactly the view Core reads, by definition. Nothing here changes
  `blockSpentCoins?`, `BlockInputsValid` or `BlockSupplyPremises`.

  The two computations agree wherever the tree's set and Core's are related
  by `UtxoSet.FilteredOf` and every transaction's created outpoints are
  distinct and fresh in the tree's running set after its spends (the
  hypothesis of `UtxoSet.FilteredOf.applyTxs`). Then, when Core's lists
  exist, the tree's lists are the same lists, and when the tree's lists
  exist with only spendable coins, Core's lists are those lists. The
  freshness hypothesis excludes exactly the case where they part: an output
  recreating an unspent outpoint. When that output is unspendable, Core
  keeps the old coin and the tree replaces it, so a later spend of the
  outpoint in the same block finds a spendable coin in Core's view and an
  unspendable one in the tree's. Recreating an unspent outpoint needs a
  repeated txid, and happens only where BIP30 is not checked.

  Checked claims:

  * `UtxoSet.blockSpentCoinsCore?_eq_some_iff`: Core's computation succeeds
    with a list of coin lists exactly when there is one list per
    transaction, a coinbase-shaped transaction's list is empty, and every
    other transaction's list is the lookup of its inputs in the set with
    the transactions before it applied by `UtxoSet.applyTxsCore`.
  * `spentCoinsAligned_of_blockSpentCoinsCore?`: Core's coin lists, when
    they exist, are aligned with the transactions.
  * `UtxoSet.checkBlockInputsCore_iff`: the checker decides
    `BlockInputsValidCore`, the five `CheckTxInputs` premises of every
    transaction that is not coinbase-shaped against Core's running view.
  * `BlockInputsValidCore.valueOut_le`: under that fold, every transaction
    that is not coinbase-shaped has an output value at most the value of
    its coin list.
  * `UtxoSet.totalValue_applyCore_le`: Core's action of a transaction with
    distinct spent outpoints gives a total that, plus the values held at
    the spent outpoints, is at most the old total plus the output values.
  * `UtxoSet.totalValue_applyTxsCore_le_of_supplyPremisesCore`: a block
    satisfying `BlockSupplyPremisesCore` raises the total value of the set
    by at most the subsidy at its height, under Core's fold.
  * `UtxoSet.FilteredOf.blockSpentCoins?_of_core`: in related sets, with
    fresh created outpoints, when Core's computation gives a list of coin
    lists, the tree's computation gives the same list.
  * `UtxoSet.FilteredOf.blockSpentCoinsCore?_of_spendable`: in related sets,
    with fresh created outpoints, when the tree's computation gives a list
    of coin lists whose coins are all spendable, Core's computation gives
    the same list.
-/

namespace BtcLean

open Consensus

/-! ## Core's coin lists -/

/-- The coins a block's transactions spend, one list per transaction, read
from Core's running view: a coinbase-shaped transaction spends nothing,
every other transaction spends the lookup of its inputs in the set with the
transactions before it applied by `UtxoSet.applyCore`. `none` when any of
those lookups fails. -/
def UtxoSet.blockSpentCoinsCore? (utxos : UtxoSet) (height : Nat) :
    List Tx → Option (List (List Coin))
  | [] => some []
  | tx :: txs =>
    (tx.inputCoins? utxos).bind fun coins =>
      ((utxos.applyCore (tx.blockProvenance height) tx.body).blockSpentCoinsCore? height
        txs).map (coins :: ·)

/-- Applying a transaction followed by others with Core's fold is applying
the others to the set Core's action of the first one produces. -/
theorem UtxoSet.applyTxsCore_cons (utxos : UtxoSet) (height : Nat) (tx : Tx) (txs : List Tx) :
    utxos.applyTxsCore height (tx :: txs)
      = (utxos.applyCore (tx.blockProvenance height) tx.body).applyTxsCore height txs := rfl

/-- Core's computation on a nonempty list looks up the first transaction's
coins in the set, then continues on the rest from the set Core's action of
that transaction produces. -/
theorem UtxoSet.blockSpentCoinsCore?_cons (utxos : UtxoSet) (height : Nat) (tx : Tx)
    (txs : List Tx) :
    utxos.blockSpentCoinsCore? height (tx :: txs) =
      (tx.inputCoins? utxos).bind fun coins =>
        ((utxos.applyCore (tx.blockProvenance height) tx.body).blockSpentCoinsCore? height
          txs).map (coins :: ·) := rfl

/-- Core's computation succeeds with `spentCoins` exactly when there is one
coin list per transaction and, for every index `i`, the list at `i` is what
`Tx.inputCoins?` gives for transaction `i` in the set after applying the
first `i` transactions with `UtxoSet.applyTxsCore`. -/
theorem UtxoSet.blockSpentCoinsCore?_eq_some_iff {utxos : UtxoSet} {height : Nat}
    {txs : List Tx} {spentCoins : List (List Coin)} :
    utxos.blockSpentCoinsCore? height txs = some spentCoins ↔
      spentCoins.length = txs.length ∧
        ∀ i (hcoins : i < spentCoins.length) (htxs : i < txs.length),
          txs[i].inputCoins? (utxos.applyTxsCore height (txs.take i)) = some spentCoins[i] := by
  induction txs generalizing utxos spentCoins with
  | nil => cases spentCoins <;> simp [blockSpentCoinsCore?]
  | cons tx txs ih =>
    rw [blockSpentCoinsCore?_cons, Option.bind_eq_some_iff]
    simp only [Option.map_eq_some_iff]
    cases spentCoins with
    | nil => simp
    | cons coins rest =>
      simp only [List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨c, hc, r, hr, rfl, rfl⟩
        obtain ⟨hlen, hall⟩ := ih.mp hr
        refine ⟨hlen, fun i hi₁ hi₂ => ?_⟩
        cases i with
        | zero => simpa [applyTxsCore] using hc
        | succ i =>
          simpa [applyTxsCore_cons] using hall i (by simpa using hi₁) (by simpa using hi₂)
      · rintro ⟨hlen, hall⟩
        refine ⟨coins, by simpa [applyTxsCore] using hall 0 (by simp) (by simp), rest,
          ih.mpr ⟨hlen, fun i hi₁ hi₂ => ?_⟩, rfl, rfl⟩
        have h := hall (i + 1) (by simpa using hi₁) (by simpa using hi₂)
        simp only [List.getElem_cons_succ, List.take_succ_cons, applyTxsCore_cons] at h
        exact h

namespace Consensus

/-- Core's coin lists for a block's transactions, when they exist, are
aligned with them. -/
theorem spentCoinsAligned_of_blockSpentCoinsCore? {utxos : UtxoSet} {height : Nat}
    {txs : List Tx} {spentCoins : List (List Coin)}
    (h : utxos.blockSpentCoinsCore? height txs = some spentCoins) :
    SpentCoinsAligned txs spentCoins := by
  obtain ⟨hlength, hall⟩ := UtxoSet.blockSpentCoinsCore?_eq_some_iff.mp h
  refine ⟨hlength, fun entry hentry hcoinbase => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hentry
  simp only [List.length_zip] at hi
  have hcoins := hall i (by omega) (by omega)
  simp only [List.getElem_zip] at hcoinbase ⊢
  unfold Tx.inputCoins? at hcoins
  simp only [hcoinbase, ↓reduceIte] at hcoins
  exact (Tx.spentCoins?_eq_some_iff.mp hcoins).length_eq.symm

end Consensus

/-! ## The input checks against Core's view -/

/-- Every transaction of `txs` that is not coinbase-shaped satisfies the five
`CheckTxInputs` premises at `height` against Core's running view: the set
after applying the transactions before it with `UtxoSet.applyTxsCore`. -/
def BlockInputsValidCore (utxos : UtxoSet) (height : Nat) (txs : List Tx) : Prop :=
  ∀ i (hi : i < txs.length), ¬ txs[i].Coinbase →
    txs[i].InputsValid (utxos.applyTxsCore height (txs.take i)) height

/-- Check `BlockInputsValidCore` by threading the set through the
transactions with Core's action. -/
def UtxoSet.checkBlockInputsCore (utxos : UtxoSet) (height : Nat) : List Tx → Bool
  | [] => true
  | tx :: txs =>
    (decide tx.Coinbase || tx.checkInputs utxos height)
      && (utxos.applyCore (tx.blockProvenance height) tx.body).checkBlockInputsCore height txs

/-- The checker accepts exactly when every transaction that is not
coinbase-shaped satisfies the five premises against Core's running view. -/
theorem UtxoSet.checkBlockInputsCore_iff {height : Nat} :
    ∀ {utxos : UtxoSet} {txs : List Tx},
      utxos.checkBlockInputsCore height txs = true ↔ BlockInputsValidCore utxos height txs
  | utxos, [] => by simp [checkBlockInputsCore, BlockInputsValidCore]
  | utxos, tx :: txs => by
    rw [checkBlockInputsCore, Bool.and_eq_true, checkBlockInputsCore_iff, Bool.or_eq_true,
      decide_eq_true_eq, Tx.checkInputs_iff]
    constructor
    · rintro ⟨hfirst, hrest⟩ i hi hcb
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hcb ⊢
        simpa [applyTxsCore] using hfirst.resolve_left hcb
      | succ i =>
        simpa [applyTxsCore_cons] using hrest i (by simpa using hi) (by simpa using hcb)
    · intro h
      refine ⟨?_, fun i hi hcb => ?_⟩
      · by_cases hcb : tx.Coinbase
        · exact Or.inl hcb
        · exact Or.inr (h 0 (by simp) hcb)
      · have := h (i + 1) (by simpa using hi) (by simpa using hcb)
        simpa [applyTxsCore_cons] using this

/-- Decides `BlockInputsValidCore` with `UtxoSet.checkBlockInputsCore`. -/
instance instDecidableBlockInputsValidCore (utxos : UtxoSet) (height : Nat) (txs : List Tx) :
    Decidable (BlockInputsValidCore utxos height txs) :=
  decidable_of_iff _ UtxoSet.checkBlockInputsCore_iff

namespace Consensus

/-- The input rule of a block at `height` over (UTXO set before the block,
block), against Core's running view: `BlockInputsValidCore` for its
transactions. -/
def blockInputsCoreRule (height : Nat) : Rule (UtxoSet × Block) :=
  Rule.ofDecidable fun input => BlockInputsValidCore input.1 height input.2.txs.val

end Consensus

/-- Under the input fold against Core's view, every transaction that is not
coinbase-shaped has an output value at most the value of the coin list
`blockSpentCoinsCore?` computes for it. -/
theorem BlockInputsValidCore.valueOut_le {utxos : UtxoSet} {height : Nat} {txs : List Tx}
    {spentCoins : List (List Coin)} (hvalid : BlockInputsValidCore utxos height txs)
    (hcoins : utxos.blockSpentCoinsCore? height txs = some spentCoins) :
    ∀ coins tx, (coins, tx) ∈ spentCoins.zip txs → ¬ tx.Coinbase →
      tx.valueOut ≤ coinsValue coins := by
  intro coins tx hmem hcb
  obtain ⟨hlen, hall⟩ := UtxoSet.blockSpentCoinsCore?_eq_some_iff.mp hcoins
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hi₁ : i < spentCoins.length := by simp at hi; omega
  have hi₂ : i < txs.length := by simp at hi; omega
  simp only [List.getElem_zip, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  have hlookup := hall i hi₁ hi₂
  unfold Tx.inputCoins? at hlookup
  simp only [hcb, ↓reduceIte] at hlookup
  rw [Tx.spentCoins?_coinsValue hlookup]
  exact (hvalid i hi₂ hcb).values_cover

/-! ## The supply bound under Core's fold -/

/-- Core's action of a transaction whose spent outpoints are distinct gives a
total that, plus the values the set held at the spent outpoints, is at most
the old total plus the sum of the transaction's output values. -/
theorem UtxoSet.totalValue_applyCore_le {utxos : UtxoSet} (provenance : Provenance)
    {body : TxBody} (hnodup : body.spends.Nodup) :
    totalValue (utxos.applyCore provenance body) + (body.spends.map utxos.valueAt).sum
      ≤ utxos.totalValue + (body.outputs.val.map fun output => output.value.toNat).sum := by
  have hspend := totalValue_spend_of_nodup (utxos := utxos) hnodup
  set stamped := body.creates.map fun entry => (entry.1, (⟨entry.2, provenance⟩ : Coin))
    with hstamped
  have hcreate := totalValue_create_le (utxos.spend body.spends)
    (stamped.filter fun entry => entry.2.isSpendable)
  have hvals : (stamped.map fun entry => entry.2.output.value.toNat)
      = body.outputs.val.map fun output => output.value.toNat := by
    rw [hstamped, List.map_map, ← body.creates_values]
    rfl
  have hfilter : ((stamped.filter fun entry => entry.2.isSpendable).map
      fun entry => entry.2.output.value.toNat).sum
      ≤ (stamped.map fun entry => entry.2.output.value.toNat).sum :=
    ((List.filter_sublist (l := stamped)).map _).sum_le_sum fun _ _ => Nat.zero_le _
  rw [hvals] at hfilter
  change totalValue ((utxos.spend body.spends).create
    (stamped.filter fun entry => entry.2.isSpendable)) + _ ≤ _
  omega

/-- Applying a list of transactions with Core's fold, whose coin lists
`blockSpentCoinsCore?` computes, each with distinct spent outpoints, gives a
total that, plus the value of those coins, is at most the old total plus the
transactions' output values. -/
theorem UtxoSet.totalValue_applyTxsCore_add_le :
    ∀ {utxos : UtxoSet} {height : Nat} {txs : List Tx} {spentCoins : List (List Coin)},
      utxos.blockSpentCoinsCore? height txs = some spentCoins →
      (∀ tx ∈ txs, tx.body.spends.Nodup) →
      totalValue (utxos.applyTxsCore height txs) + (spentCoins.map coinsValue).sum
        ≤ utxos.totalValue + (txs.map Tx.valueOut).sum
  | utxos, height, [], spentCoins, h, _ => by
    simp only [blockSpentCoinsCore?, Option.some.injEq] at h
    subst h
    simp [applyTxsCore]
  | utxos, height, tx :: txs, spentCoins, h, hnodup => by
    rw [blockSpentCoinsCore?_cons, Option.bind_eq_some_iff] at h
    obtain ⟨coins, hcoins, h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    have ih := totalValue_applyTxsCore_add_le hrest
      fun t ht => hnodup t (List.mem_cons_of_mem _ ht)
    have hone := totalValue_applyCore_le (utxos := utxos) (tx.blockProvenance height)
      (hnodup tx List.mem_cons_self)
    have hvalue : coinsValue coins ≤ (tx.body.spends.map utxos.valueAt).sum := by
      unfold Tx.inputCoins? at hcoins
      split_ifs at hcoins with hcb
      · simp only [Option.some.injEq] at hcoins
        subst hcoins
        simp [coinsValue]
      · exact (Tx.spentCoins?_coinsValue hcoins).le
    rw [applyTxsCore_cons]
    simp only [List.map_cons, List.sum_cons]
    unfold Tx.valueOut at ih ⊢
    omega

namespace Consensus

/-- The facts the supply bound reads for a block at `height` applied to
`utxos` with Core's fold: Core's coin lists exist, only the first
transaction may be coinbase-shaped (`bad-cb-multiple`), every transaction's
spent outpoints are distinct (`bad-txns-inputs-duplicate`), every other
transaction's coins cover its outputs (`bad-txns-in-belowout`), and the
coinbase amount rule holds (`bad-cb-amount`). -/
def BlockSupplyPremisesCore (p : ChainParams) (height : Nat) (utxos : UtxoSet)
    (block : Block) : Prop :=
  ∃ spentCoins, utxos.blockSpentCoinsCore? height block.txs.val = some spentCoins ∧
    (∀ tx ∈ block.txs.val.tail, ¬ tx.Coinbase) ∧
    (∀ tx ∈ block.txs.val, tx.body.spends.Nodup) ∧
    (∀ coins tx, (coins, tx) ∈ spentCoins.zip block.txs.val → ¬ tx.Coinbase →
      tx.valueOut ≤ coinsValue coins) ∧
    CoinbaseAmountWithinLimit p.subsidyHalvingInterval height spentCoins block

end Consensus

/-- A block satisfying `BlockSupplyPremisesCore` raises the total value of
the set by at most the subsidy at its height, under Core's fold. -/
theorem UtxoSet.totalValue_applyTxsCore_le_of_supplyPremisesCore {p : ChainParams}
    {height : Nat} {utxos : UtxoSet} {block : Block}
    (h : BlockSupplyPremisesCore p height utxos block) :
    totalValue (utxos.applyTxsCore height block.txs.val)
      ≤ utxos.totalValue + blockSubsidy p.subsidyHalvingInterval height := by
  obtain ⟨spentCoins, hcoins, htail, hnodup, hcover, hamount⟩ := h
  have happly := totalValue_applyTxsCore_add_le hcoins hnodup
  have hconserve := sum_valueOut_le_of_coinbaseAmount htail hcover hamount
  omega

/-! ## Relation to the tree's coin lists -/

/-- In related sets, a transaction's coins found in Core's set are found, the
same, in the tree's set. -/
theorem UtxoSet.FilteredOf.inputCoins?_of_core {core tree : UtxoSet}
    (h : UtxoSet.FilteredOf core tree) {tx : Tx} {coins : List Coin}
    (hcoins : tx.inputCoins? core = some coins) : tx.inputCoins? tree = some coins := by
  unfold Tx.inputCoins? at hcoins ⊢
  split_ifs at hcoins ⊢ with hcb
  · exact hcoins
  · rw [Tx.spentCoins?_eq_some_iff] at hcoins ⊢
    refine hcoins.imp fun input coin hlookup => ?_
    rw [h input.prevout] at hlookup
    exact (Option.filter_eq_some_iff.mp hlookup).1

/-- In related sets, a transaction's coins found in the tree's set, all
spendable, are found, the same, in Core's set. -/
theorem UtxoSet.FilteredOf.inputCoins?_of_spendable {core tree : UtxoSet}
    (h : UtxoSet.FilteredOf core tree) {tx : Tx} {coins : List Coin}
    (hcoins : tx.inputCoins? tree = some coins)
    (hspendable : ∀ coin ∈ coins, coin.isSpendable = true) :
    tx.inputCoins? core = some coins := by
  unfold Tx.inputCoins? at hcoins ⊢
  split_ifs at hcoins ⊢ with hcb
  · exact hcoins
  · rw [Tx.spentCoins?_eq_some_iff] at hcoins ⊢
    clear hcb
    generalize tx.body.inputs.val = inputs at hcoins ⊢
    induction hcoins with
    | nil => exact .nil
    | cons hhead _ ih =>
      exact .cons (h.lookup_of_spendable hhead (hspendable _ List.mem_cons_self))
        (ih fun c hc => hspendable c (List.mem_cons_of_mem _ hc))

/-- In related sets, when every transaction has at most `2 ^ 32` outputs and
creates no outpoint the tree's running set holds after its spends, Core's
computation giving `spentCoins` means the tree's computation gives
`spentCoins` too. -/
theorem UtxoSet.FilteredOf.blockSpentCoins?_of_core {height : Nat} :
    ∀ {core tree : UtxoSet} {txs : List Tx} {spentCoins : List (List Coin)},
      UtxoSet.FilteredOf core tree →
      (∀ i (hi : i < txs.length), txs[i].body.outputs.val.length ≤ 2 ^ 32 ∧
        ∀ o ∈ txs[i].body.creates.map Prod.fst,
          o ∉ (tree.applyTxs height (txs.take i)).spend txs[i].body.spends) →
      core.blockSpentCoinsCore? height txs = some spentCoins →
      tree.blockSpentCoins? height txs = some spentCoins
  | _, _, [], _, _, _, hcoins => hcoins
  | core, tree, tx :: txs, spentCoins, h, hall, hcoins => by
    rw [blockSpentCoinsCore?_cons, Option.bind_eq_some_iff] at hcoins
    obtain ⟨coins, hfirst, hrest⟩ := hcoins
    rw [Option.map_eq_some_iff] at hrest
    obtain ⟨rest, hrest, rfl⟩ := hrest
    have hone := hall 0 (by simp)
    have hnext := h.apply (tx.blockProvenance height) hone.1 hone.2
    have ih : (tree.apply (tx.blockProvenance height) tx.body).blockSpentCoins? height txs =
        some rest := UtxoSet.FilteredOf.blockSpentCoins?_of_core (txs := txs) hnext
      (fun i hi => hall (i + 1) (by simp only [List.length_cons]; omega)) hrest
    rw [blockSpentCoins?_cons, h.inputCoins?_of_core hfirst]
    simp [ih]

/-- In related sets, when every transaction has at most `2 ^ 32` outputs and
creates no outpoint the tree's running set holds after its spends, the
tree's computation giving `spentCoins`, every coin of which is spendable,
means Core's computation gives `spentCoins` too. -/
theorem UtxoSet.FilteredOf.blockSpentCoinsCore?_of_spendable {height : Nat} :
    ∀ {core tree : UtxoSet} {txs : List Tx} {spentCoins : List (List Coin)},
      UtxoSet.FilteredOf core tree →
      (∀ i (hi : i < txs.length), txs[i].body.outputs.val.length ≤ 2 ^ 32 ∧
        ∀ o ∈ txs[i].body.creates.map Prod.fst,
          o ∉ (tree.applyTxs height (txs.take i)).spend txs[i].body.spends) →
      tree.blockSpentCoins? height txs = some spentCoins →
      (∀ coins ∈ spentCoins, ∀ coin ∈ coins, coin.isSpendable = true) →
      core.blockSpentCoinsCore? height txs = some spentCoins
  | _, _, [], _, _, _, hcoins, _ => hcoins
  | core, tree, tx :: txs, spentCoins, h, hall, hcoins, hspendable => by
    rw [blockSpentCoins?_cons, Option.bind_eq_some_iff] at hcoins
    obtain ⟨coins, hfirst, hrest⟩ := hcoins
    rw [Option.map_eq_some_iff] at hrest
    obtain ⟨rest, hrest, rfl⟩ := hrest
    have hone := hall 0 (by simp)
    have hnext := h.apply (tx.blockProvenance height) hone.1 hone.2
    have ih : (core.applyCore (tx.blockProvenance height) tx.body).blockSpentCoinsCore? height
        txs = some rest :=
      UtxoSet.FilteredOf.blockSpentCoinsCore?_of_spendable (txs := txs) hnext
      (fun i hi => hall (i + 1) (by simp only [List.length_cons]; omega)) hrest
      fun c hc => hspendable c (List.mem_cons_of_mem _ hc)
    rw [blockSpentCoinsCore?_cons,
      h.inputCoins?_of_spendable hfirst (hspendable coins List.mem_cons_self)]
    simp [ih]

end BtcLean
