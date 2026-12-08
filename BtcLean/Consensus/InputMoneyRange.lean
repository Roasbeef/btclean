import BtcLean.Consensus.ChainFreshOutpoints
/-!
  # The `MoneyRange` checks on inputs and fees cannot fail on a valid chain

  Core's `CheckTxInputs` (`src/consensus/tx_verify.cpp:184-200`) checks
  that each spent coin's value and the running sum of them are in
  `MoneyRange` (`bad-txns-inputvalues-outofrange`), and that the fee is
  (`bad-txns-fee-outofrange`). `Tx.InputsValid` keeps both, as
  `input_values_bounded` and `fee_bounded`, because it is stated over an
  arbitrary coin set. `ConnectBlock` also checks that the running sum of
  the block's fees is in `MoneyRange`
  (`bad-txns-accumulated-fee-outofrange`, `src/validation.cpp:2628-2633`),
  the `fees` conjunct of `BlockConnects`. This module proves that over the
  coin views a valid chain actually produces, all three are implied by the
  other premises: inputs present and mature, inputs covering outputs, and
  distinct spent outpoints (`bad-txns-inputs-duplicate`, a
  `CheckTransaction` rule). The results hold for any parameters satisfying
  `ChainParams.SubsidyBelowMaxMoney` (`Consensus/BlockSubsidy.lean`): a
  halving interval from 1 to 210,000. Mainnet satisfies it, and the
  `_mainnet` theorems are corollaries; `Networks/ValidChain.lean` checks
  the other four networks. No definition is changed.

  ## The running view inside a block

  A transaction reads Core's running view: the set before the block with
  the transactions before it in the block applied (`UtxoSet.applyTxsCore`).
  That view's total value is not bounded by `maxMoney` in general. The
  coinbase may claim the fees of the later transactions of the block, and
  the coins that pay those fees are still in the view, so the view's total
  can exceed the set before the block by up to the subsidy plus all the
  block's fees. The bound therefore uses a smaller measure,
  `UtxoSet.matureValue`: the total value of the coins of the view that are
  mature at the block's height. Every coin a transaction may spend is
  mature (`spends_mature`), and:

  * the coins the coinbase creates are coinbase coins at the block's
    height, so they are not mature there, and the coinbase's spend and any
    overwrite only remove value: the measure does not grow;
  * a transaction that is not coinbase-shaped removes mature coins worth
    its input value and adds coins worth at most its output value, which
    is at most its input value: the measure falls by at least its fee;
  * before the block the measure is at most the set's total value, which
    on a valid chain under `ChainParams.SubsidyBelowMaxMoney` is below
    `maxMoney` (`ValidChain.totalValue_lt_maxMoney`).

  So at every position of every block, the mature coins of the running view
  are worth less than `maxMoney`, and a transaction with distinct inputs
  that are mature spends less than `maxMoney`. Its fee is at most its input
  value, so it is in range too. Summing the falls over the block, the fees
  of all its transactions are at most the mature value before the block, so
  the accumulated fee is below `maxMoney` as well.

  ## What is not redundant

  The output-side checks of `CheckTransaction` (`bad-txns-vout-toolarge`,
  `bad-txns-txouttotal-toolarge`, `Tx.TotalOutputValueLeMaxMoney`) are not
  implied by anything here: a transaction's outputs are its own data, and
  the input cover premise bounds them only once the inputs are bounded,
  which is what is proved here; the coinbase's outputs are bounded only by
  the coinbase amount rule. They stay as they are.

  Checked claims:

  * `UtxoSet.matureValue_le_totalValue`: the mature coins of a set are worth
    at most its total value.
  * `UtxoSet.spentValue_le_matureValue`: the coins at distinct outpoints, all
    mature where present, are worth at most the set's mature value.
  * `UtxoSet.matureValue_applyCore_le_of_coinbase`,
    `UtxoSet.matureValue_applyCore_le_of_cover`,
    `UtxoSet.matureValue_applyCore_le_of_inputsValid`: Core's action of a
    coinbase-shaped transaction, or of a transaction with distinct inputs
    that are mature and cover its outputs, does not raise the mature value
    at that height.
  * `UtxoSet.matureValue_applyCore_add_fee_le_of_cover`: Core's action of a
    transaction with distinct inputs that are mature and cover its outputs
    lowers the mature value by at least its fee.
  * `UtxoSet.matureValue_applyTxsCore_take_le`: Core's fold does not raise
    the mature value at any position when every transaction that is not
    coinbase-shaped has distinct, mature inputs covering its outputs.
  * `UtxoSet.blockFees_add_matureValue_le`,
    `BlockInputsValidCore.blockFees_le_totalValue`: under the same
    premises, Core's coin lists, when they exist, have a fee sum that plus
    the mature value after the transactions is at most the mature value
    before them, and so at most the total value of the set before them.
  * `BlockConnects.matureValue_applyTxsCore_take_le`: in a block that
    connects, the mature value of Core's running view at every position is
    at most the total value of the set before the block.
  * `ValidChain.spentValue_lt_maxMoney`: on a valid chain under
    `ChainParams.SubsidyBelowMaxMoney`, at every position of every block, a
    transaction with distinct inputs that are mature at the block's height
    spends less than `maxMoney` in total and in each input.
  * `ValidChain.inputsValid_iff`: under the same parameters, at every
    position of every block, a transaction with distinct inputs satisfies
    `Tx.InputsValid` exactly when its inputs are present and mature and
    cover its outputs: the two `MoneyRange` premises are implied.
  * `ValidChain.blockInputsValidCore_iff`: under the same parameters, for
    any block whose non-coinbase transactions have distinct inputs,
    `BlockInputsValidCore` from the chain's final state holds exactly when
    every non-coinbase transaction's inputs are present, mature and cover
    its outputs. The block need not connect: only the premises without
    `MoneyRange` are assumed for the transactions before each one.
  * `ValidChain.blockFees_lt_maxMoney`, `ValidChain.feesRule_holds_of_inputs`:
    under the same parameters, for any block whose non-coinbase
    transactions have distinct inputs and pass `BlockInputsValidCore` from
    the chain's final state, Core's coin lists, when they exist, have a fee
    sum below `maxMoney`, so the `fees` conjunct of `BlockConnects` holds.
  * `BlockInputsValidCore.exists_blockSpentCoinsCore?`: when every
    transaction that is not coinbase-shaped passes the input checks against
    Core's running view, Core's coin lists exist.
  * `ValidChain.feesRule_holds_of_blockInputsValidCore`: under the same
    parameters, for any block whose non-coinbase transactions have distinct
    inputs and pass `BlockInputsValidCore` from the chain's final state,
    the `fees` conjunct of `BlockConnects` holds, with no hypothesis on
    Core's coin lists.
  * `ValidChain.spentValue_lt_maxMoney_mainnet`,
    `ValidChain.inputsValid_iff_mainnet`,
    `ValidChain.blockInputsValidCore_iff_mainnet`: the same on mainnet.
-/
namespace BtcLean

open Consensus

/-! ## The mature value of a set -/

/-- The weight of a coin in the mature value at `height`: its value when it
is mature there, zero otherwise. -/
def Coin.matureWeight (height : Nat) (coin : Coin) : Nat :=
  if coin.isMature height then coin.output.value.toNat else 0

/-- The total value of the coins of the set that are mature at `height`. -/
def UtxoSet.matureValue (utxos : UtxoSet) (height : Nat) : Nat :=
  (utxos.entries.map fun entry => entry.2.matureWeight height).sum

/-- The mature weight the set holds at an outpoint: the coin's value if the
coin there is mature, zero if it is not or if there is none. -/
def UtxoSet.matureAt (utxos : UtxoSet) (height : Nat) (outpoint : OutPoint) : Nat :=
  ((utxos.lookup outpoint).map fun coin => coin.matureWeight height).getD 0

/-- A coin's mature weight is at most its value. -/
theorem Coin.matureWeight_le (height : Nat) (coin : Coin) :
    coin.matureWeight height ≤ coin.output.value.toNat := by
  unfold matureWeight
  split <;> omega

/-- The mature coins of a set are worth at most its total value. -/
theorem UtxoSet.matureValue_le_totalValue (utxos : UtxoSet) (height : Nat) :
    utxos.matureValue height ≤ utxos.totalValue :=
  Multiset.sum_map_le_sum_map _ _ fun entry _ => entry.2.matureWeight_le height

/-- Inserting a coin at a fresh key adds its mature weight. -/
private theorem UtxoSet.matureValue_insert {utxos : UtxoSet} {height : Nat} {o : OutPoint}
    {c : Coin} (h : o ∉ utxos) :
    UtxoSet.matureValue (utxos.insert o c) height
      = c.matureWeight height + utxos.matureValue height := by
  rw [matureValue, matureValue, Finmap.entries_insert_of_notMem h, Multiset.map_cons,
    Multiset.sum_cons]

/-- Erasing a present outpoint removes exactly its mature weight. -/
private theorem UtxoSet.matureValue_erase {utxos : UtxoSet} {height : Nat} {o : OutPoint}
    (h : o ∈ utxos) :
    UtxoSet.matureValue (utxos.erase o) height + utxos.matureAt height o
      = utxos.matureValue height := by
  obtain ⟨c, hc⟩ := Finmap.mem_iff.mp h
  have hins := matureValue_insert (height := height) (c := c)
    (Finmap.notMem_erase_self (a := o) (s := utxos))
  rw [Finmap.insert_erase hc] at hins
  have hat : utxos.matureAt height o = c.matureWeight height := by simp [matureAt, hc]
  omega

/-- The mature weight at an outpoint is untouched by erasing a different
one. -/
private theorem UtxoSet.matureAt_erase_ne {utxos : UtxoSet} {height : Nat} {o o' : OutPoint}
    (h : o ≠ o') : UtxoSet.matureAt (utxos.erase o') height o = utxos.matureAt height o := by
  rw [matureAt, matureAt, Finmap.lookup_erase_ne h]

/-- Inserting a coin at any key gives a mature value at most the coin's
mature weight plus the old mature value. -/
private theorem UtxoSet.matureValue_insert_le (utxos : UtxoSet) (height : Nat) (o : OutPoint)
    (c : Coin) :
    UtxoSet.matureValue (utxos.insert o c) height
      ≤ c.matureWeight height + utxos.matureValue height := by
  by_cases h : o ∈ utxos
  · have hsame : utxos.insert o c = (utxos.erase o).insert o c :=
      Finmap.ext_lookup fun x => by
        by_cases hx : x = o
        · subst hx
          rw [Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_insert_of_ne _ hx,
            Finmap.lookup_erase_ne hx]
    rw [hsame, matureValue_insert Finmap.notMem_erase_self]
    have := matureValue_erase (height := height) h
    omega
  · rw [matureValue_insert h]

/-- Creating keyed coins gives a mature value at most the old one plus the
coins' mature weights. -/
private theorem UtxoSet.matureValue_create_le (utxos : UtxoSet) (height : Nat)
    (coins : List (OutPoint × Coin)) :
    (utxos.create coins).matureValue height
      ≤ utxos.matureValue height + (coins.map fun e => e.2.matureWeight height).sum := by
  induction coins generalizing utxos with
  | nil => simp [create]
  | cons hd tl ih =>
    change (create (utxos.insert hd.1 hd.2) tl).matureValue height ≤ _
    have hrest := ih (utxos.insert hd.1 hd.2)
    have hone := matureValue_insert_le utxos height hd.1 hd.2
    rw [List.map_cons, List.sum_cons]
    omega

/-- Spending distinct outpoints removes exactly their mature weights. -/
private theorem UtxoSet.matureValue_spend_of_nodup {utxos : UtxoSet} {height : Nat}
    {outpoints : List OutPoint} (hnodup : outpoints.Nodup) :
    (utxos.spend outpoints).matureValue height + (outpoints.map (utxos.matureAt height)).sum
      = utxos.matureValue height := by
  induction outpoints generalizing utxos with
  | nil => simp [spend]
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    have hmap : tl.map (utxos.matureAt height)
        = tl.map (UtxoSet.matureAt (utxos.erase hd) height) :=
      List.map_congr_left fun o ho =>
        (matureAt_erase_ne fun (heq : o = hd) => hnodup.1 (heq ▸ ho)).symm
    have hrest := ih (utxos := utxos.erase hd) hnodup.2
    change (spend (utxos.erase hd) tl).matureValue height + _ = _
    rw [List.map_cons, List.sum_cons, hmap]
    by_cases hmem : hd ∈ utxos
    · have herase := matureValue_erase (height := height) hmem
      omega
    · have hzero : utxos.matureAt height hd = 0 := by
        rw [matureAt, Finmap.lookup_eq_none.mpr hmem]
        rfl
      rw [hzero]
      rw [erase_of_notMem hmem] at hrest ⊢
      omega

/-- Spending any outpoints does not raise the mature value. -/
private theorem UtxoSet.matureValue_spend_le (utxos : UtxoSet) (height : Nat)
    (outpoints : List OutPoint) :
    (utxos.spend outpoints).matureValue height ≤ utxos.matureValue height := by
  induction outpoints generalizing utxos with
  | nil => exact le_rfl
  | cons hd tl ih =>
    change (spend (utxos.erase hd) tl).matureValue height ≤ _
    refine (ih _).trans ?_
    by_cases hmem : hd ∈ utxos
    · have := matureValue_erase (height := height) hmem
      omega
    · rw [erase_of_notMem hmem]

/-- At an outpoint whose coin, if any, is mature, the mature weight is the
value held there. -/
private theorem UtxoSet.matureAt_eq_valueAt {utxos : UtxoSet} {height : Nat} {o : OutPoint}
    (h : ∀ coin, utxos.lookup o = some coin → coin.Mature height) :
    utxos.matureAt height o = utxos.valueAt o := by
  unfold matureAt valueAt
  cases hlookup : utxos.lookup o with
  | none => rfl
  | some coin =>
    have hm := Coin.isMature_iff.mpr (h coin hlookup)
    simp [Coin.matureWeight, hm]

/-- The coins at distinct outpoints, each mature where the set holds one,
are worth at most the set's mature value. -/
theorem UtxoSet.spentValue_le_matureValue {utxos : UtxoSet} {height : Nat}
    {outpoints : List OutPoint} (hnodup : outpoints.Nodup)
    (hmature : ∀ o ∈ outpoints, ∀ coin, utxos.lookup o = some coin → coin.Mature height) :
    (outpoints.map utxos.valueAt).sum ≤ utxos.matureValue height := by
  have hspend := matureValue_spend_of_nodup (utxos := utxos) (height := height) hnodup
  have hmap : outpoints.map (utxos.matureAt height) = outpoints.map utxos.valueAt :=
    List.map_congr_left fun o ho => matureAt_eq_valueAt (hmature o ho)
  rw [hmap] at hspend
  omega

/-- Core's action of a coinbase-shaped transaction at `height` does not
raise the mature value at `height`: the coins it creates are coinbase coins
from `height`, not mature there. -/
theorem UtxoSet.matureValue_applyCore_le_of_coinbase (utxos : UtxoSet) {height : Nat}
    {tx : Tx} (hcb : tx.Coinbase) :
    (utxos.applyCore (tx.blockProvenance height) tx.body).matureValue height
      ≤ utxos.matureValue height := by
  unfold applyCore
  have hcreate := matureValue_create_le (utxos.spend tx.body.spends) height
    ((tx.body.creates.map fun entry =>
      (entry.1, (⟨entry.2, tx.blockProvenance height⟩ : Coin))).filter
        fun entry => entry.2.isSpendable)
  have hzero : (((tx.body.creates.map fun entry =>
      (entry.1, (⟨entry.2, tx.blockProvenance height⟩ : Coin))).filter
        fun entry => entry.2.isSpendable).map fun e => e.2.matureWeight height).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he, -⟩ := List.mem_filter.mp he
    obtain ⟨entry, -, rfl⟩ := List.mem_map.mp he
    simp [Coin.matureWeight, Coin.isMature, Tx.blockProvenance, hcb, coinbaseMaturity]
  have hspend := matureValue_spend_le utxos height tx.body.spends
  omega

/-- Core's action of a transaction with distinct spent outpoints, whose
spent coins are mature at `height` and cover its outputs, lowers the mature
value at `height` by at least its fee: the new mature value plus the input
value minus the output value is at most the old mature value. -/
theorem UtxoSet.matureValue_applyCore_add_fee_le_of_cover {utxos : UtxoSet} {height : Nat}
    {tx : Tx} (hnodup : tx.body.spends.Nodup)
    (hmature : ∀ o ∈ tx.body.spends, ∀ coin, utxos.lookup o = some coin → coin.Mature height)
    (hcover : (tx.body.outputs.val.map fun o => o.value.toNat).sum
      ≤ (tx.body.spends.map utxos.valueAt).sum) :
    (utxos.applyCore (tx.blockProvenance height) tx.body).matureValue height
        + ((tx.body.spends.map utxos.valueAt).sum
          - (tx.body.outputs.val.map fun o => o.value.toNat).sum)
      ≤ utxos.matureValue height := by
  unfold applyCore
  set stamped := tx.body.creates.map fun entry =>
    (entry.1, (⟨entry.2, tx.blockProvenance height⟩ : Coin)) with hstamped
  have hcreate := matureValue_create_le (utxos.spend tx.body.spends) height
    (stamped.filter fun entry => entry.2.isSpendable)
  have hspend := matureValue_spend_of_nodup (utxos := utxos) (height := height) hnodup
  have hmap : tx.body.spends.map (utxos.matureAt height) = tx.body.spends.map utxos.valueAt :=
    List.map_congr_left fun o ho => matureAt_eq_valueAt (hmature o ho)
  rw [hmap] at hspend
  have hfilter : ((stamped.filter fun entry => entry.2.isSpendable).map
      fun e => e.2.matureWeight height).sum
      ≤ (stamped.map fun e => e.2.matureWeight height).sum :=
    ((List.filter_sublist (l := stamped)).map _).sum_le_sum fun _ _ => Nat.zero_le _
  have hweights : (stamped.map fun e => e.2.matureWeight height).sum
      ≤ (stamped.map fun e => e.2.output.value.toNat).sum :=
    List.sum_le_sum fun e _ => e.2.matureWeight_le height
  have hvals : (stamped.map fun e => e.2.output.value.toNat)
      = tx.body.outputs.val.map fun output => output.value.toNat := by
    rw [hstamped, List.map_map, ← tx.body.creates_values]
    rfl
  rw [hvals] at hweights
  omega

/-- Core's action of a transaction with distinct spent outpoints, whose
spent coins are mature at `height` and cover its outputs, does not raise the
mature value at `height`: it removes mature coins worth its input value and
adds coins worth at most its output value. -/
theorem UtxoSet.matureValue_applyCore_le_of_cover {utxos : UtxoSet} {height : Nat}
    {tx : Tx} (hnodup : tx.body.spends.Nodup)
    (hmature : ∀ o ∈ tx.body.spends, ∀ coin, utxos.lookup o = some coin → coin.Mature height)
    (hcover : (tx.body.outputs.val.map fun o => o.value.toNat).sum
      ≤ (tx.body.spends.map utxos.valueAt).sum) :
    (utxos.applyCore (tx.blockProvenance height) tx.body).matureValue height
      ≤ utxos.matureValue height :=
  (Nat.le_add_right _ _).trans (matureValue_applyCore_add_fee_le_of_cover hnodup hmature hcover)

/-- Core's action of a transaction with distinct spent outpoints that
passes the input checks at `height` does not raise the mature value at
`height`. -/
theorem UtxoSet.matureValue_applyCore_le_of_inputsValid {utxos : UtxoSet} {height : Nat}
    {tx : Tx} (hnodup : tx.body.spends.Nodup) (hvalid : tx.InputsValid utxos height) :
    (utxos.applyCore (tx.blockProvenance height) tx.body).matureValue height
      ≤ utxos.matureValue height :=
  matureValue_applyCore_le_of_cover hnodup hvalid.spends_mature hvalid.values_cover

/-- Core's fold over a list of transactions does not raise the mature value
at `height`, at any position, when every transaction that is not
coinbase-shaped has distinct spent outpoints whose coins in the running
view are mature at `height` and cover its outputs. -/
theorem UtxoSet.matureValue_applyTxsCore_take_le {utxos : UtxoSet} {height : Nat}
    {txs : List Tx}
    (hall : ∀ j (hj : j < txs.length), ¬ txs[j].Coinbase →
      txs[j].body.spends.Nodup ∧
      (∀ o ∈ txs[j].body.spends, ∀ coin,
        (utxos.applyTxsCore height (txs.take j)).lookup o = some coin → coin.Mature height) ∧
      (txs[j].body.outputs.val.map fun o => o.value.toNat).sum
        ≤ (txs[j].body.spends.map (utxos.applyTxsCore height (txs.take j)).valueAt).sum) :
    ∀ i, i ≤ txs.length →
      (utxos.applyTxsCore height (txs.take i)).matureValue height ≤ utxos.matureValue height := by
  intro i
  induction i with
  | zero => intro _; simp [applyTxsCore]
  | succ i ih =>
    intro hi
    rw [List.take_succ_eq_append_getElem (by omega), applyTxsCore_concat]
    refine le_trans ?_ (ih (by omega))
    by_cases hcb : txs[i].Coinbase
    · exact matureValue_applyCore_le_of_coinbase _ hcb
    · obtain ⟨hnodup, hmature, hcover⟩ := hall i (by omega) hcb
      exact matureValue_applyCore_le_of_cover hnodup hmature hcover

/-- When Core's coin lists for a list of transactions exist, and every
transaction that is not coinbase-shaped has distinct spent outpoints whose
coins in the running view are mature at `height` and cover its outputs, the
fee sum of the transactions plus the mature value at `height` after them is
at most the mature value before them. -/
theorem UtxoSet.blockFees_add_matureValue_le {height : Nat} :
    ∀ {utxos : UtxoSet} {txs : List Tx} {spentCoins : List (List Coin)},
      utxos.blockSpentCoinsCore? height txs = some spentCoins →
      (∀ j (hj : j < txs.length), ¬ txs[j].Coinbase →
        txs[j].body.spends.Nodup ∧
        (∀ o ∈ txs[j].body.spends, ∀ coin,
          (utxos.applyTxsCore height (txs.take j)).lookup o = some coin →
            coin.Mature height) ∧
        (txs[j].body.outputs.val.map fun o => o.value.toNat).sum
          ≤ (txs[j].body.spends.map (utxos.applyTxsCore height (txs.take j)).valueAt).sum) →
      blockFees spentCoins txs + (utxos.applyTxsCore height txs).matureValue height
        ≤ utxos.matureValue height
  | utxos, [], spentCoins, hcoins, _ => by
    simp only [blockSpentCoinsCore?, Option.some.injEq] at hcoins
    subst hcoins
    simp [blockFees, applyTxsCore]
  | utxos, tx :: txs, spentCoins, hcoins, hall => by
    rw [blockSpentCoinsCore?_cons, Option.bind_eq_some_iff] at hcoins
    obtain ⟨coins, hcoinsTx, hrest⟩ := hcoins
    rw [Option.map_eq_some_iff] at hrest
    obtain ⟨rest, hrest, rfl⟩ := hrest
    have hall' : ∀ j (hj : j < txs.length), ¬ txs[j].Coinbase →
        txs[j].body.spends.Nodup ∧
        (∀ o ∈ txs[j].body.spends, ∀ coin,
          ((utxos.applyCore (tx.blockProvenance height) tx.body).applyTxsCore height
            (txs.take j)).lookup o = some coin → coin.Mature height) ∧
        (txs[j].body.outputs.val.map fun o => o.value.toNat).sum
          ≤ (txs[j].body.spends.map
            ((utxos.applyCore (tx.blockProvenance height) tx.body).applyTxsCore height
              (txs.take j)).valueAt).sum := fun j hj hcb => by
      have := hall (j + 1) (by simpa using hj) (by simpa using hcb)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, applyTxsCore_cons] using this
    have ih := blockFees_add_matureValue_le hrest hall'
    have hfees : blockFees (coins :: rest) (tx :: txs) = loopFee coins tx + blockFees rest txs := by
      simp [blockFees, List.zipWith_cons_cons]
    rw [hfees, applyTxsCore_cons]
    by_cases hcb : tx.Coinbase
    · have hzero : loopFee coins tx = 0 := by simp [loopFee, hcb]
      have hle := matureValue_applyCore_le_of_coinbase utxos (height := height) hcb
      omega
    · have hfirst := hall 0 (by simp) hcb
      have hnil : utxos.applyTxsCore height [] = utxos := rfl
      simp only [List.getElem_cons_zero, List.take_zero, hnil] at hfirst
      obtain ⟨hnodup, hmature, hcover⟩ := hfirst
      have hspent : tx.spentCoins? utxos = some coins := by
        simpa [Tx.inputCoins?, hcb] using hcoinsTx
      have hfee : loopFee coins tx = (tx.body.spends.map utxos.valueAt).sum
          - (tx.body.outputs.val.map fun o => o.value.toNat).sum := by
        simp only [loopFee, hcb, ↓reduceIte, txFee, Tx.spentCoins?_coinsValue hspent, Tx.valueOut]
      have hstep := matureValue_applyCore_add_fee_le_of_cover hnodup hmature hcover
      omega

/-- When Core's coin lists for a block's transactions exist, and every
transaction that is not coinbase-shaped has distinct spent outpoints and
passes the input checks against Core's running view, the fee sum is at most
the total value of the set before the block. -/
theorem BlockInputsValidCore.blockFees_le_totalValue {utxos : UtxoSet} {height : Nat}
    {txs : List Tx} (hinputs : BlockInputsValidCore utxos height txs)
    (hnodup : ∀ tx ∈ txs, ¬ tx.Coinbase → tx.body.spends.Nodup)
    {spentCoins : List (List Coin)}
    (hcoins : utxos.blockSpentCoinsCore? height txs = some spentCoins) :
    blockFees spentCoins txs ≤ utxos.totalValue := by
  have hfees := UtxoSet.blockFees_add_matureValue_le hcoins fun j hj hcb =>
    ⟨hnodup _ (List.getElem_mem hj) hcb, (hinputs j hj hcb).spends_mature,
      (hinputs j hj hcb).values_cover⟩
  have htotal := utxos.matureValue_le_totalValue height
  omega

/-- When every transaction of a list that is not coinbase-shaped passes the
input checks against Core's running view, Core's coin lists for the list
exist. -/
theorem BlockInputsValidCore.exists_blockSpentCoinsCore? {height : Nat} :
    ∀ {utxos : UtxoSet} {txs : List Tx}, BlockInputsValidCore utxos height txs →
      ∃ spentCoins, utxos.blockSpentCoinsCore? height txs = some spentCoins
  | utxos, [], _ => ⟨[], rfl⟩
  | utxos, tx :: txs, hinputs => by
    have hrest : BlockInputsValidCore (utxos.applyCore (tx.blockProvenance height) tx.body)
        height txs := fun i hi hcb => by
      have := hinputs (i + 1) (by simpa using hi) (by simpa using hcb)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, UtxoSet.applyTxsCore_cons]
        using this
    obtain ⟨rest, hrestCoins⟩ := exists_blockSpentCoinsCore? hrest
    have hfirst : (tx.inputCoins? utxos).isSome := by
      rw [Option.isSome_iff_ne_none, Ne, Tx.inputCoins?_eq_none_iff, Tx.spentCoins?_eq_none_iff]
      rintro ⟨hcb, input, hinput, hmissing⟩
      have hvalid := hinputs 0 (by simp) (by simpa using hcb)
      have hnil : utxos.applyTxsCore height [] = utxos := rfl
      simp only [List.getElem_cons_zero, List.take_zero, hnil] at hvalid
      exact hmissing (hvalid.spends_mem _ (List.mem_map_of_mem hinput))
    obtain ⟨coins, hcoins⟩ := Option.isSome_iff_exists.mp hfirst
    exact ⟨coins :: rest, by
      rw [UtxoSet.blockSpentCoinsCore?_cons, hcoins, Option.bind_some, hrestCoins,
        Option.map_some]⟩

end BtcLean

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- In a block that connects onto a state, the mature value at the state's
next height of Core's running view before every transaction is at most the
total value of the state's coin set. -/
theorem BlockConnects.matureValue_applyTxsCore_take_le {pow : PowParams}
    {params : ChainParams} {s : ChainState} {b : Block} (h : BlockConnects pow params s b) :
    ∀ i, i ≤ b.txs.val.length →
      (s.utxos.applyTxsCore s.height (b.txs.val.take i)).matureValue s.height
        ≤ s.utxos.totalValue := by
  have hinputs : BlockInputsValidCore s.utxos s.height b.txs.val := h.inputs
  intro i hi
  refine le_trans (UtxoSet.matureValue_applyTxsCore_take_le (fun j hj hcb => ?_) i hi)
    (s.utxos.matureValue_le_totalValue s.height)
  have hpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact absurd (h.coinbase_zero hj) hcb
    · exact hpos
  have hvalid := hinputs j hj hcb
  exact ⟨(h.wellFormed_of_pos hj hpos).allInputOutpointsDistinct, hvalid.spends_mature,
    hvalid.values_cover⟩

section Chain

variable {pow : PowParams} {params : ChainParams} {genesis : Block} {blocks : List Block}

/-- Under parameters whose subsidy schedule pays less than `maxMoney`, the
state before block `n` of a valid chain holds less than `maxMoney` in
total. -/
private theorem totalValue_take_lt_maxMoney
    (h : ValidChain pow params (genesis :: blocks)) (hparams : params.SubsidyBelowMaxMoney)
    (n : Nat) :
    ((ChainState.genesis params).successors (blocks.take n)).utxos.totalValue < maxMoney := by
  have hsplit : genesis :: blocks = (genesis :: blocks.take n) ++ blocks.drop n := by
    simp
  rw [hsplit] at h
  exact ((ValidChain.of_append h (List.cons_ne_nil _ _)).totalValue_lt_maxMoney hparams).2

/-- On a valid chain under parameters whose subsidy schedule pays less than
`maxMoney`, before any transaction of any block, a transaction whose spent
outpoints are distinct, and whose spent coins in Core's running view are
mature at the block's height, spends less than `maxMoney` in total, and so
less than `maxMoney` in each input. -/
theorem ValidChain.spentValue_lt_maxMoney
    (h : ValidChain pow params (genesis :: blocks)) (hparams : params.SubsidyBelowMaxMoney)
    {n : Nat} (hn : n < blocks.length) {i : Nat} (hi : i ≤ blocks[n].txs.val.length) {tx : Tx}
    (hnodup : tx.body.spends.Nodup)
    (hmature : ∀ o ∈ tx.body.spends, ∀ coin,
      (((ChainState.genesis params).successors (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis params).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)).lookup o = some coin →
      coin.Mature ((ChainState.genesis params).successors (blocks.take n)).height) :
    (tx.body.spends.map (((ChainState.genesis params).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis params).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)).valueAt).sum < maxMoney ∧
      ∀ o ∈ tx.body.spends, (((ChainState.genesis params).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis params).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)).valueAt o < maxMoney := by
  have hsum := (UtxoSet.spentValue_le_matureValue hnodup hmature).trans
    ((h.2.getElem n hn).matureValue_applyTxsCore_take_le i hi)
  have htotal := totalValue_take_lt_maxMoney h hparams n
  refine ⟨by omega, fun o ho => ?_⟩
  have hle := List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := (((ChainState.genesis params).successors
      (blocks.take n)).utxos.applyTxsCore
      ((ChainState.genesis params).successors (blocks.take n)).height
      (blocks[n].txs.val.take i)).valueAt) ho)
  omega

/-- On a valid chain under parameters whose subsidy schedule pays less than
`maxMoney`, before any transaction of any block, a transaction whose spent
outpoints are distinct satisfies the five `CheckTxInputs` premises against
Core's running view exactly when its inputs are present and mature and cover
its outputs: the input-value and fee `MoneyRange` premises follow from the
others. -/
theorem ValidChain.inputsValid_iff
    (h : ValidChain pow params (genesis :: blocks)) (hparams : params.SubsidyBelowMaxMoney)
    {n : Nat} (hn : n < blocks.length) {i : Nat} (hi : i ≤ blocks[n].txs.val.length) {tx : Tx}
    (hnodup : tx.body.spends.Nodup) :
    tx.InputsValid (((ChainState.genesis params).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis params).successors (blocks.take n)).height
        (blocks[n].txs.val.take i))
        ((ChainState.genesis params).successors (blocks.take n)).height ↔
      (∀ o ∈ tx.body.spends, o ∈ ((ChainState.genesis params).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis params).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)) ∧
      (∀ o ∈ tx.body.spends, ∀ coin, (((ChainState.genesis params).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis params).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)).lookup o = some coin →
        coin.Mature ((ChainState.genesis params).successors (blocks.take n)).height) ∧
      (tx.body.outputs.val.map fun o => o.value.toNat).sum
        ≤ (tx.body.spends.map (((ChainState.genesis params).successors
          (blocks.take n)).utxos.applyTxsCore
          ((ChainState.genesis params).successors (blocks.take n)).height
          (blocks[n].txs.val.take i)).valueAt).sum := by
  constructor
  · intro hvalid
    exact ⟨hvalid.spends_mem, hvalid.spends_mature, hvalid.values_cover⟩
  · rintro ⟨hmem, hmature, hcover⟩
    have hbound := (h.spentValue_lt_maxMoney hparams hn hi hnodup hmature).1
    exact ⟨hmem, hmature, by omega, hcover, by omega⟩

/-- On a valid chain under parameters whose subsidy schedule pays less than
`maxMoney`, for any block whose transactions that are not coinbase-shaped
have distinct spent outpoints, the input checks of the block against Core's
running view from the chain's final state hold exactly when every
transaction that is not coinbase-shaped has its inputs present and mature
and covering its outputs: the input-value and fee `MoneyRange` premises
never decide the result. -/
theorem ValidChain.blockInputsValidCore_iff
    (h : ValidChain pow params (genesis :: blocks)) (hparams : params.SubsidyBelowMaxMoney)
    (b : Block) (hnodup : ∀ tx ∈ b.txs.val, ¬ tx.Coinbase → tx.body.spends.Nodup) :
    BlockInputsValidCore ((ChainState.genesis params).successors blocks).utxos
        ((ChainState.genesis params).successors blocks).height b.txs.val ↔
      ∀ i (hi : i < b.txs.val.length), ¬ b.txs.val[i].Coinbase →
        (∀ o ∈ b.txs.val[i].body.spends,
          o ∈ ((ChainState.genesis params).successors blocks).utxos.applyTxsCore
            ((ChainState.genesis params).successors blocks).height
            (b.txs.val.take i)) ∧
        (∀ o ∈ b.txs.val[i].body.spends, ∀ coin,
          (((ChainState.genesis params).successors blocks).utxos.applyTxsCore
            ((ChainState.genesis params).successors blocks).height
            (b.txs.val.take i)).lookup o = some coin →
          coin.Mature ((ChainState.genesis params).successors blocks).height) ∧
        (b.txs.val[i].body.outputs.val.map fun o => o.value.toNat).sum
          ≤ (b.txs.val[i].body.spends.map
            (((ChainState.genesis params).successors blocks).utxos.applyTxsCore
              ((ChainState.genesis params).successors blocks).height
              (b.txs.val.take i)).valueAt).sum := by
  constructor
  · intro hvalid i hi hcb
    exact ⟨(hvalid i hi hcb).spends_mem, (hvalid i hi hcb).spends_mature,
      (hvalid i hi hcb).values_cover⟩
  · intro hall i hi hcb
    have hfold := UtxoSet.matureValue_applyTxsCore_take_le
      (fun j hj hcbj => ⟨hnodup _ (List.getElem_mem hj) hcbj, (hall j hj hcbj).2⟩) i hi.le
    obtain ⟨hmem, hmature, hcover⟩ := hall i hi hcb
    have hsum := (UtxoSet.spentValue_le_matureValue (hnodup _ (List.getElem_mem hi) hcb)
      hmature).trans hfold
    have htotal := (UtxoSet.matureValue_le_totalValue _
      ((ChainState.genesis params).successors blocks).height).trans_lt
      (h.totalValue_lt_maxMoney hparams).2
    exact ⟨hmem, hmature, by omega, hcover, by omega⟩

/-- On a valid chain under parameters whose subsidy schedule pays less than
`maxMoney`, for any block whose transactions that are not coinbase-shaped
have distinct spent outpoints and pass the input checks against Core's
running view from the chain's final state, Core's coin lists for the block,
when they exist, have a fee sum below `maxMoney`. -/
theorem ValidChain.blockFees_lt_maxMoney
    (h : ValidChain pow params (genesis :: blocks)) (hparams : params.SubsidyBelowMaxMoney)
    (b : Block) (hnodup : ∀ tx ∈ b.txs.val, ¬ tx.Coinbase → tx.body.spends.Nodup)
    (hinputs : BlockInputsValidCore ((ChainState.genesis params).successors blocks).utxos
      ((ChainState.genesis params).successors blocks).height b.txs.val)
    {spentCoins : List (List Coin)}
    (hcoins : ((ChainState.genesis params).successors blocks).utxos.blockSpentCoinsCore?
      ((ChainState.genesis params).successors blocks).height b.txs.val = some spentCoins) :
    blockFees spentCoins b.txs.val < maxMoney :=
  (hinputs.blockFees_le_totalValue hnodup hcoins).trans_lt (h.totalValue_lt_maxMoney hparams).2

/-- On a valid chain under parameters whose subsidy schedule pays less than
`maxMoney`, for any block whose transactions that are not coinbase-shaped
have distinct spent outpoints and pass the input checks against Core's
running view from the chain's final state, and for which Core's coin lists
exist, the accumulated-fee conjunct of `BlockConnects` holds: the
fee sum Core rejects with `bad-txns-accumulated-fee-outofrange` is in range. -/
theorem ValidChain.feesRule_holds_of_inputs
    (h : ValidChain pow params (genesis :: blocks)) (hparams : params.SubsidyBelowMaxMoney)
    (b : Block) (hnodup : ∀ tx ∈ b.txs.val, ¬ tx.Coinbase → tx.body.spends.Nodup)
    (hinputs : BlockInputsValidCore ((ChainState.genesis params).successors blocks).utxos
      ((ChainState.genesis params).successors blocks).height b.txs.val)
    (hcoins : ∃ spentCoins,
      ((ChainState.genesis params).successors blocks).utxos.blockSpentCoinsCore?
        ((ChainState.genesis params).successors blocks).height b.txs.val = some spentCoins) :
    (Rule.onCoins (fun _ => blockFeesRule) fun input => input.2.txs.val).Holds
      (connectInput ((ChainState.genesis params).successors blocks) b) := by
  obtain ⟨spentCoins, hspent⟩ := hcoins
  exact ⟨spentCoins, hspent, (UtxoSet.blockSpentCoinsCore?_eq_some_iff.mp hspent).1,
    (h.blockFees_lt_maxMoney hparams b hnodup hinputs hspent).le⟩

/-- On a valid chain under parameters whose subsidy schedule pays less than
`maxMoney`, for any block whose transactions that are not coinbase-shaped
have distinct spent outpoints and pass the input checks against Core's
running view from the chain's final state, the accumulated-fee conjunct of
`BlockConnects` holds: the fee sum Core rejects with
`bad-txns-accumulated-fee-outofrange` is in range. -/
theorem ValidChain.feesRule_holds_of_blockInputsValidCore
    (h : ValidChain pow params (genesis :: blocks)) (hparams : params.SubsidyBelowMaxMoney)
    (b : Block) (hnodup : ∀ tx ∈ b.txs.val, ¬ tx.Coinbase → tx.body.spends.Nodup)
    (hinputs : BlockInputsValidCore ((ChainState.genesis params).successors blocks).utxos
      ((ChainState.genesis params).successors blocks).height b.txs.val) :
    (Rule.onCoins (fun _ => blockFeesRule) fun input => input.2.txs.val).Holds
      (connectInput ((ChainState.genesis params).successors blocks) b) :=
  h.feesRule_holds_of_inputs hparams b hnodup hinputs hinputs.exists_blockSpentCoinsCore?

/-- On a valid mainnet chain, before any transaction of any block, a
transaction whose spent outpoints are distinct, and whose spent coins in
Core's running view are mature at the block's height, spends less than
`maxMoney` in total, and so less than `maxMoney` in each input. -/
theorem ValidChain.spentValue_lt_maxMoney_mainnet
    (h : ValidChain pow ChainParams.mainnet (genesis :: blocks)) {n : Nat}
    (hn : n < blocks.length) {i : Nat} (hi : i ≤ blocks[n].txs.val.length) {tx : Tx}
    (hnodup : tx.body.spends.Nodup)
    (hmature : ∀ o ∈ tx.body.spends, ∀ coin,
      (((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)).lookup o = some coin →
      coin.Mature ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height) :
    (tx.body.spends.map (((ChainState.genesis ChainParams.mainnet).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)).valueAt).sum < maxMoney ∧
      ∀ o ∈ tx.body.spends, (((ChainState.genesis ChainParams.mainnet).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)).valueAt o < maxMoney :=
  h.spentValue_lt_maxMoney ChainParams.mainnet_subsidyBelowMaxMoney hn hi hnodup hmature

/-- On a valid mainnet chain, before any transaction of any block, a
transaction whose spent outpoints are distinct satisfies the five
`CheckTxInputs` premises against Core's running view exactly when its
inputs are present and mature and cover its outputs: the input-value and
fee `MoneyRange` premises follow from the others. -/
theorem ValidChain.inputsValid_iff_mainnet
    (h : ValidChain pow ChainParams.mainnet (genesis :: blocks)) {n : Nat}
    (hn : n < blocks.length) {i : Nat} (hi : i ≤ blocks[n].txs.val.length) {tx : Tx}
    (hnodup : tx.body.spends.Nodup) :
    tx.InputsValid (((ChainState.genesis ChainParams.mainnet).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height
        (blocks[n].txs.val.take i))
        ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height ↔
      (∀ o ∈ tx.body.spends, o ∈ ((ChainState.genesis ChainParams.mainnet).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)) ∧
      (∀ o ∈ tx.body.spends, ∀ coin, (((ChainState.genesis ChainParams.mainnet).successors
        (blocks.take n)).utxos.applyTxsCore
        ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height
        (blocks[n].txs.val.take i)).lookup o = some coin →
        coin.Mature ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height) ∧
      (tx.body.outputs.val.map fun o => o.value.toNat).sum
        ≤ (tx.body.spends.map (((ChainState.genesis ChainParams.mainnet).successors
          (blocks.take n)).utxos.applyTxsCore
          ((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).height
          (blocks[n].txs.val.take i)).valueAt).sum :=
  h.inputsValid_iff ChainParams.mainnet_subsidyBelowMaxMoney hn hi hnodup

/-- On a valid mainnet chain, for any block whose transactions that are not
coinbase-shaped have distinct spent outpoints, the input checks of the block
against Core's running view from the chain's final state hold exactly when
every transaction that is not coinbase-shaped has its inputs present and
mature and covering its outputs: the input-value and fee `MoneyRange`
premises never decide the result. -/
theorem ValidChain.blockInputsValidCore_iff_mainnet
    (h : ValidChain pow ChainParams.mainnet (genesis :: blocks)) (b : Block)
    (hnodup : ∀ tx ∈ b.txs.val, ¬ tx.Coinbase → tx.body.spends.Nodup) :
    BlockInputsValidCore ((ChainState.genesis ChainParams.mainnet).successors blocks).utxos
        ((ChainState.genesis ChainParams.mainnet).successors blocks).height b.txs.val ↔
      ∀ i (hi : i < b.txs.val.length), ¬ b.txs.val[i].Coinbase →
        (∀ o ∈ b.txs.val[i].body.spends,
          o ∈ ((ChainState.genesis ChainParams.mainnet).successors blocks).utxos.applyTxsCore
            ((ChainState.genesis ChainParams.mainnet).successors blocks).height
            (b.txs.val.take i)) ∧
        (∀ o ∈ b.txs.val[i].body.spends, ∀ coin,
          (((ChainState.genesis ChainParams.mainnet).successors blocks).utxos.applyTxsCore
            ((ChainState.genesis ChainParams.mainnet).successors blocks).height
            (b.txs.val.take i)).lookup o = some coin →
          coin.Mature ((ChainState.genesis ChainParams.mainnet).successors blocks).height) ∧
        (b.txs.val[i].body.outputs.val.map fun o => o.value.toNat).sum
          ≤ (b.txs.val[i].body.spends.map
            (((ChainState.genesis ChainParams.mainnet).successors blocks).utxos.applyTxsCore
              ((ChainState.genesis ChainParams.mainnet).successors blocks).height
              (b.txs.val.take i)).valueAt).sum :=
  h.blockInputsValidCore_iff ChainParams.mainnet_subsidyBelowMaxMoney b hnodup

end Chain

end BtcLean.Consensus
