import BtcLean.Chainstate.ValueBound
import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Consensus.BlockSubsidy
import BtcLean.Consensus.Rule
/-!
  # Block fees, the coinbase amount, and the supply bound

  Bitcoin Core v28.0's `ConnectBlock` (`src/validation.cpp`) adds, for every
  transaction that is not a coinbase, the fee `Consensus::CheckTxInputs`
  returns (`src/consensus/tx_verify.cpp:197-203`: value in minus value out)
  to a running total `nFees`, and fails with
  `bad-txns-accumulated-fee-outofrange` as soon as the total leaves
  `MoneyRange` (`validation.cpp:2628-2633`). After the loop it fails with
  `bad-cb-amount` when the first transaction's total output value exceeds
  `nFees + GetBlockSubsidy(height)` (`validation.cpp:2688-2693`).

  The fees are computed here from the coin lists `UtxoSet.blockSpentCoins?`
  gives (`Consensus/BlockSpentCoins.lean`): the coins of a transaction are
  the lookups of its inputs in the set as updated by the transactions
  before it, which is the view `CheckTxInputs` reads. A transaction's fee is
  the value of its coins minus its output value, in `Nat`. When the outputs
  exceed the inputs the `Nat` difference is zero; such a transaction fails
  `bad-txns-in-belowout` in Core before its fee is added, and the input rule
  (`Tx.Admissible.values_cover`, or the block fold of
  `Consensus/BlockInputs.lean`) rejects it here, so the truncated value is
  never the one a passing block uses.

  Core skips coinbase-shaped transactions (`IsCoinBase`) when summing fees,
  and reads the coinbase amount from `block.vtx[0]`, the first transaction.
  Both are transcribed as written: the fee sum skips by shape, the amount
  rule reads the first transaction. In a block that passed `CheckBlock`
  only the first transaction has the coinbase shape (`bad-cb-missing`,
  `bad-cb-multiple`, `validation.cpp:4031-4036`). A block with no
  transaction has a coinbase amount of zero here; Core never reaches this
  point for one, because `CheckBlock` rejects it first.

  Every fee is a natural number, so Core's running `MoneyRange` check passes
  exactly when the final sum is in range (`runningFeesInRange_iff`), which is
  the requirement stated here.

  The coin-list rules require one coin list per transaction, so a missing
  list cannot drop a transaction's fee; the rules over (UTXO set, block)
  compute the lists and fail when a coin is missing.

  The supply bound needs facts from several rules: the coin lists exist,
  only the first transaction has the coinbase shape, every transaction's
  spent outpoints are distinct (`bad-txns-inputs-duplicate`,
  `CheckTransaction`), every other transaction's inputs cover its outputs
  (`bad-txns-in-belowout`), and the coinbase amount rule. They are
  collected in `BlockSupplyPremises`, over the tree's fold
  `UtxoSet.applyTxs`, and the bound is proved for any chain of blocks each
  of which satisfies it. The composed block rule `BlockConnects` threads
  Core's fold instead; the same bound over it is
  `BlockSupplyPremisesCore` (`Consensus/BlockCoreView.lean`), and over valid
  chains `ValidChain.totalValue_mainnet_lt_maxMoney`
  (`Consensus/ValidChain.lean`). The
  bound needs no freshness: an overwritten coin only lowers the total
  (`Chainstate/ValueBound.lean`).

  Checked claims:

  * `Tx.spentCoins?_coinsValue`: when the inputs' lookup succeeds, the value
    of the coin list is the sum of the values the set holds at the spent
    outpoints.
  * `runningFeesInRange_iff`: Core's running fee check from a total in
    range passes exactly when the total plus the remaining fees is at most
    `maxMoney`.
  * `blockFeesRule_holds_iff`, `coinbaseAmountRule_holds_iff`: the two
    coin-list rules hold exactly when there is one coin list per transaction
    and the fee sum is at most `maxMoney`, respectively the first
    transaction's output value is at most the fee sum plus the subsidy.
  * `blockFeesUtxoRule_holds_iff_of_eq_some`,
    `coinbaseAmountUtxoRule_holds_iff_of_eq_some`: when the coin lists
    computed from the set are `spentCoins`, the rules over (UTXO set, block)
    are the coin-list rules on `spentCoins`.
  * `blockFeesUtxoRule_check_eq_false_of_eq_none`,
    `coinbaseAmountUtxoRule_check_eq_false_of_eq_none`: when a coin is
    missing, both rules over (UTXO set, block) fail.
  * `blockFees_add_sum_valueOut`: for transactions that are not
    coinbase-shaped and whose coins cover their outputs, the fee sum plus
    the output values is the value of the coins.
  * `sum_valueOut_le_of_coinbaseAmount`: value conservation for a block. The
    total output value of all its transactions is at most the total value
    of the coins they spend plus the subsidy, when only the first
    transaction may be coinbase-shaped, every other transaction's coins
    cover its outputs, and the coinbase amount rule holds.
  * `UtxoSet.totalValue_applyTxs_add_le`: applying a block's transactions
    gives a total that, plus the value of the coins they spend, is at most
    the old total plus their output values.
  * `UtxoSet.totalValue_applyTxs_le_of_supplyPremises`: a block satisfying
    `BlockSupplyPremises` raises the set's total value by at most the
    subsidy at its height.
  * `UtxoSet.totalValue_applyBlocks_le`: after a chain of blocks each
    satisfying `BlockSupplyPremises`, the total value is at most the initial
    total plus the subsidies of their heights.
  * `UtxoSet.totalValue_applyBlocks_mainnet_lt_maxMoney`: on mainnet, from
    the empty set, the total value after any such chain is at most
    2,099,999,997,690,000 satoshis, which is below `maxMoney`.
-/

namespace BtcLean

/-- The sum of a transaction's output values (`CTransaction::GetValueOut`),
in `Nat`. -/
def Tx.valueOut (tx : Tx) : Nat :=
  (tx.body.outputs.val.map fun output => output.value.toNat).sum

namespace Consensus

/-- The sum of the values of a list of coins, in `Nat`. -/
def coinsValue (coins : List Coin) : Nat :=
  (coins.map fun coin => coin.output.value.toNat).sum

/-- A transaction's fee given the coins it spends: their value minus its
output value (`txfee` in `CheckTxInputs`), truncated at zero in `Nat`. -/
def txFee (coins : List Coin) (tx : Tx) : Nat :=
  coinsValue coins - tx.valueOut

/-- The fee a block's loop adds for one transaction: zero for a
coinbase-shaped transaction, otherwise `txFee`. -/
def loopFee (coins : List Coin) (tx : Tx) : Nat :=
  if tx.Coinbase then 0 else txFee coins tx

/-- The fees of a block's transactions, each with its coin list
(`nFees`). -/
def blockFees (spentCoins : List (List Coin)) (txs : List Tx) : Nat :=
  (List.zipWith loopFee spentCoins txs).sum

/-- The output value of a block's first transaction, zero for a block with
no transaction (`block.vtx[0]->GetValueOut()`). -/
def coinbaseValueOut (block : Block) : Nat :=
  (block.txs.val.head?.map Tx.valueOut).getD 0

end Consensus

open Consensus

/-- When the lookup of a transaction's inputs succeeds with `coins`, the
value of `coins` is the sum of the values the set holds at the outpoints the
inputs spend. -/
theorem Tx.spentCoins?_coinsValue {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
    (h : tx.spentCoins? utxos = some coins) :
    coinsValue coins = (tx.body.spends.map utxos.valueAt).sum := by
  have hall := Tx.spentCoins?_eq_some_iff.mp h
  unfold TxBody.spends
  clear h
  generalize tx.body.inputs.val = inputs at hall ⊢
  induction hall with
  | nil => rfl
  | @cons input coin inputs coins hhead _ ih =>
    simp only [coinsValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, UtxoSet.valueAt, hhead]
    rfl

namespace Consensus

/-! ## The accumulated-fee rule -/

/-- Core's loop (`validation.cpp:2628-2633`): add each fee to the running
total and fail as soon as it exceeds `maxMoney`. -/
def runningFeesInRange (total : Nat) : List Nat → Bool
  | [] => true
  | fee :: fees => decide (total + fee ≤ maxMoney) && runningFeesInRange (total + fee) fees

/-- From a total within `maxMoney`, Core's running fee check passes exactly
when the total plus the sum of the remaining fees is at most `maxMoney`. -/
theorem runningFeesInRange_iff {total : Nat} (h : total ≤ maxMoney) (fees : List Nat) :
    runningFeesInRange total fees = true ↔ total + fees.sum ≤ maxMoney := by
  induction fees generalizing total with
  | nil => simpa [runningFeesInRange] using h
  | cons fee fees ih =>
    simp only [runningFeesInRange, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons]
    constructor
    · rintro ⟨step, rest⟩
      have := (ih step).mp rest
      omega
    · intro sum
      have step : total + fee ≤ maxMoney := by omega
      exact ⟨step, (ih step).mpr (by omega)⟩

/-- The accumulated-fee requirement: one coin list per transaction, and the
fee sum is at most `maxMoney` (`bad-txns-accumulated-fee-outofrange`). -/
def BlockFeesInRange (spentCoins : List (List Coin)) (txs : List Tx) : Prop :=
  spentCoins.length = txs.length ∧ blockFees spentCoins txs ≤ maxMoney

/-- Decides `BlockFeesInRange` by comparing numbers. -/
instance instDecidableBlockFeesInRange (spentCoins : List (List Coin)) (txs : List Tx) :
    Decidable (BlockFeesInRange spentCoins txs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The accumulated-fee rule over (coins spent by each transaction,
transactions). -/
def blockFeesRule : Rule (List (List Coin) × List Tx) :=
  Rule.ofDecidable fun input => BlockFeesInRange input.1 input.2

/-- The accumulated-fee rule holds exactly when there is one coin list per
transaction and the fee sum is at most `maxMoney`. -/
theorem blockFeesRule_holds_iff (spentCoins : List (List Coin)) (txs : List Tx) :
    blockFeesRule.Holds (spentCoins, txs) ↔
      spentCoins.length = txs.length ∧ blockFees spentCoins txs ≤ maxMoney :=
  Iff.rfl

/-- On one coin list per transaction, the accumulated-fee rule's checker is
Core's running check from 0 over the fees the loop adds. -/
theorem blockFeesRule_check_eq_running {spentCoins : List (List Coin)} {txs : List Tx}
    (hlen : spentCoins.length = txs.length) :
    blockFeesRule.check (spentCoins, txs) =
      runningFeesInRange 0 (List.zipWith loopFee spentCoins txs) := by
  apply Bool.eq_iff_iff.mpr
  rw [blockFeesRule.check_iff, runningFeesInRange_iff (Nat.zero_le _), Nat.zero_add]
  exact ⟨fun h => h.2, fun h => ⟨hlen, h⟩⟩

/-! ## The coinbase amount rule -/

/-- The coinbase amount requirement for a block at `height`: one coin list
per transaction, and the first transaction's output value is at most the
fee sum plus the subsidy (`bad-cb-amount`). -/
def CoinbaseAmountWithinLimit (halvingInterval height : Nat) (spentCoins : List (List Coin))
    (block : Block) : Prop :=
  spentCoins.length = block.txs.val.length ∧
    coinbaseValueOut block ≤ blockFees spentCoins block.txs.val
      + blockSubsidy halvingInterval height

/-- Decides `CoinbaseAmountWithinLimit` by comparing numbers. -/
instance instDecidableCoinbaseAmountWithinLimit (halvingInterval height : Nat)
    (spentCoins : List (List Coin)) (block : Block) :
    Decidable (CoinbaseAmountWithinLimit halvingInterval height spentCoins block) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The coinbase amount rule for a block at `height` under the parameters
`p`, over (coins spent by each transaction, block). -/
def coinbaseAmountRule (p : ChainParams) (height : Nat) : Rule (List (List Coin) × Block) :=
  Rule.ofDecidable fun input =>
    CoinbaseAmountWithinLimit p.subsidyHalvingInterval height input.1 input.2

/-- The coinbase amount rule holds exactly when there is one coin list per
transaction and the first transaction's output value is at most the fee sum
plus the subsidy at the height. -/
theorem coinbaseAmountRule_holds_iff (p : ChainParams) (height : Nat)
    (spentCoins : List (List Coin)) (block : Block) :
    (coinbaseAmountRule p height).Holds (spentCoins, block) ↔
      spentCoins.length = block.txs.val.length ∧
        coinbaseValueOut block ≤ blockFees spentCoins block.txs.val
          + blockSubsidy p.subsidyHalvingInterval height :=
  Iff.rfl

/-! ## The rules over the UTXO set -/

/-- The accumulated-fee rule for a block at `height` over (UTXO set before
the block, block): the coin lists come from `UtxoSet.blockSpentCoins?`, and
the rule fails when a coin is missing. -/
def blockFeesUtxoRule (height : Nat) : Rule (UtxoSet × Block) :=
  Rule.ofDecidable fun input =>
    ∃ spentCoins ∈ input.1.blockSpentCoins? height input.2.txs.val,
      BlockFeesInRange spentCoins input.2.txs.val

/-- The coinbase amount rule for a block at `height` under the parameters
`p` over (UTXO set before the block, block): the coin lists come from
`UtxoSet.blockSpentCoins?`, and the rule fails when a coin is missing. -/
def coinbaseAmountUtxoRule (p : ChainParams) (height : Nat) : Rule (UtxoSet × Block) :=
  Rule.ofDecidable fun input =>
    ∃ spentCoins ∈ input.1.blockSpentCoins? height input.2.txs.val,
      CoinbaseAmountWithinLimit p.subsidyHalvingInterval height spentCoins input.2

/-- When the coin lists computed from the set are `spentCoins`, the
accumulated-fee rule over (UTXO set, block) is the coin-list rule on
`spentCoins`. -/
theorem blockFeesUtxoRule_holds_iff_of_eq_some (height : Nat) {utxos : UtxoSet}
    {block : Block} {spentCoins : List (List Coin)}
    (h : utxos.blockSpentCoins? height block.txs.val = some spentCoins) :
    (blockFeesUtxoRule height).Holds (utxos, block) ↔
      blockFeesRule.Holds (spentCoins, block.txs.val) := by
  change (∃ s ∈ utxos.blockSpentCoins? height block.txs.val, _) ↔ _
  rw [h]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  exact Iff.rfl

/-- When the coin lists computed from the set are `spentCoins`, the
coinbase amount rule over (UTXO set, block) is the coin-list rule on
`spentCoins`. -/
theorem coinbaseAmountUtxoRule_holds_iff_of_eq_some (p : ChainParams) (height : Nat)
    {utxos : UtxoSet} {block : Block} {spentCoins : List (List Coin)}
    (h : utxos.blockSpentCoins? height block.txs.val = some spentCoins) :
    (coinbaseAmountUtxoRule p height).Holds (utxos, block) ↔
      (coinbaseAmountRule p height).Holds (spentCoins, block) := by
  change (∃ s ∈ utxos.blockSpentCoins? height block.txs.val, _) ↔ _
  rw [h]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  exact Iff.rfl

/-- When some coin a block spends is missing from the set as updated by the
transactions before it, the accumulated-fee rule over (UTXO set, block)
fails. -/
theorem blockFeesUtxoRule_check_eq_false_of_eq_none (height : Nat) {utxos : UtxoSet}
    {block : Block} (h : utxos.blockSpentCoins? height block.txs.val = none) :
    (blockFeesUtxoRule height).check (utxos, block) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (blockFeesUtxoRule height).check_iff]
  change ¬ ∃ s ∈ utxos.blockSpentCoins? height block.txs.val, _
  rw [h]
  simp

/-- When some coin a block spends is missing from the set as updated by the
transactions before it, the coinbase amount rule over (UTXO set, block)
fails. -/
theorem coinbaseAmountUtxoRule_check_eq_false_of_eq_none (p : ChainParams) (height : Nat)
    {utxos : UtxoSet} {block : Block}
    (h : utxos.blockSpentCoins? height block.txs.val = none) :
    (coinbaseAmountUtxoRule p height).check (utxos, block) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (coinbaseAmountUtxoRule p height).check_iff]
  change ¬ ∃ s ∈ utxos.blockSpentCoins? height block.txs.val, _
  rw [h]
  simp

/-! ## Value conservation for a block -/

/-- For transactions none of which is coinbase-shaped, each paired with a
coin list whose value covers its outputs, the fee sum plus the output values
is the value of the coins. -/
theorem blockFees_add_sum_valueOut :
    ∀ {spentCoins : List (List Coin)} {txs : List Tx}, spentCoins.length = txs.length →
      (∀ coins tx, (coins, tx) ∈ spentCoins.zip txs →
        ¬ tx.Coinbase ∧ tx.valueOut ≤ coinsValue coins) →
      blockFees spentCoins txs + (txs.map Tx.valueOut).sum
        = (spentCoins.map coinsValue).sum
  | [], [], _, _ => by simp [blockFees]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | coins :: spentCoins, tx :: txs, hlen, hall => by
    have hrest := blockFees_add_sum_valueOut (spentCoins := spentCoins) (txs := txs)
      (by simpa using hlen) fun c t hmem => hall c t (List.mem_cons_of_mem _ hmem)
    obtain ⟨hcb, hcover⟩ := hall coins tx List.mem_cons_self
    unfold blockFees at hrest ⊢
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, loopFee, hcb, ↓reduceIte,
      txFee]
    omega

/-- Value conservation for a block: when only the first transaction may be
coinbase-shaped, every other transaction's coins cover its outputs, and the
coinbase amount rule holds, the total output value of the block's
transactions is at most the total value of the coins they spend plus the
subsidy. -/
theorem sum_valueOut_le_of_coinbaseAmount {halvingInterval height : Nat}
    {spentCoins : List (List Coin)} {block : Block}
    (htail : ∀ tx ∈ block.txs.val.tail, ¬ tx.Coinbase)
    (hcover : ∀ coins tx, (coins, tx) ∈ spentCoins.zip block.txs.val → ¬ tx.Coinbase →
      tx.valueOut ≤ coinsValue coins)
    (hamount : CoinbaseAmountWithinLimit halvingInterval height spentCoins block) :
    (block.txs.val.map Tx.valueOut).sum
      ≤ (spentCoins.map coinsValue).sum + blockSubsidy halvingInterval height := by
  obtain ⟨hlen, hle⟩ := hamount
  unfold coinbaseValueOut at hle
  revert hlen hle hcover htail
  cases block.txs.val with
  | nil => intros; simp
  | cons tx txs =>
    cases spentCoins with
    | nil => intro _ _ hlen; simp at hlen
    | cons coins rest =>
      intro htail hcover hlen hle
      have hrest := blockFees_add_sum_valueOut (spentCoins := rest) (txs := txs)
        (by simpa using hlen) fun c t hmem =>
          ⟨htail t (List.of_mem_zip hmem).2,
            hcover c t (List.mem_cons_of_mem _ hmem) (htail t (List.of_mem_zip hmem).2)⟩
      have hfirst : loopFee coins tx ≤ coinsValue coins := by
        unfold loopFee txFee
        split_ifs <;> omega
      unfold blockFees at hle hrest
      simp only [List.head?_cons, Option.map_some, Option.getD_some, List.zipWith_cons_cons,
        List.sum_cons] at hle
      simp only [List.map_cons, List.sum_cons]
      omega

end Consensus

/-! ## The UTXO set after a block -/

open Consensus

/-- Applying a list of transactions whose coin lists `blockSpentCoins?`
computes, each with distinct spent outpoints, gives a total that, plus the
value of those coins, is at most the old total plus the transactions'
output values. -/
theorem UtxoSet.totalValue_applyTxs_add_le :
    ∀ {utxos : UtxoSet} {height : Nat} {txs : List Tx} {spentCoins : List (List Coin)},
      utxos.blockSpentCoins? height txs = some spentCoins →
      (∀ tx ∈ txs, tx.body.spends.Nodup) →
      totalValue (utxos.applyTxs height txs) + (spentCoins.map coinsValue).sum
        ≤ utxos.totalValue + (txs.map Tx.valueOut).sum
  | utxos, height, [], spentCoins, h, _ => by
    simp only [blockSpentCoins?, Option.some.injEq] at h
    subst h
    simp [applyTxs]
  | utxos, height, tx :: txs, spentCoins, h, hnodup => by
    rw [blockSpentCoins?_cons, Option.bind_eq_some_iff] at h
    obtain ⟨coins, hcoins, h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    have ih := totalValue_applyTxs_add_le hrest fun t ht => hnodup t (List.mem_cons_of_mem _ ht)
    have hone := totalValue_apply_le (utxos := utxos) (tx.blockProvenance height)
      (hnodup tx List.mem_cons_self)
    have hvalue : coinsValue coins ≤ (tx.body.spends.map utxos.valueAt).sum := by
      unfold Tx.inputCoins? at hcoins
      split_ifs at hcoins with hcb
      · simp only [Option.some.injEq] at hcoins
        subst hcoins
        simp [coinsValue]
      · exact (Tx.spentCoins?_coinsValue hcoins).le
    rw [applyTxs_cons]
    simp only [List.map_cons, List.sum_cons]
    unfold Tx.valueOut at ih ⊢
    omega

namespace Consensus

/-- The facts the supply bound reads for a block at `height` applied to
`utxos`: the coin lists exist, only the first transaction may be
coinbase-shaped (`bad-cb-multiple`), every transaction's spent outpoints are
distinct (`bad-txns-inputs-duplicate`), every other transaction's coins
cover its outputs (`bad-txns-in-belowout`), and the coinbase amount rule
holds (`bad-cb-amount`). -/
def BlockSupplyPremises (p : ChainParams) (height : Nat) (utxos : UtxoSet) (block : Block) :
    Prop :=
  ∃ spentCoins, utxos.blockSpentCoins? height block.txs.val = some spentCoins ∧
    (∀ tx ∈ block.txs.val.tail, ¬ tx.Coinbase) ∧
    (∀ tx ∈ block.txs.val, tx.body.spends.Nodup) ∧
    (∀ coins tx, (coins, tx) ∈ spentCoins.zip block.txs.val → ¬ tx.Coinbase →
      tx.valueOut ≤ coinsValue coins) ∧
    CoinbaseAmountWithinLimit p.subsidyHalvingInterval height spentCoins block

end Consensus

/-- A block satisfying `BlockSupplyPremises` raises the total value of the
set by at most the subsidy at its height. -/
theorem UtxoSet.totalValue_applyTxs_le_of_supplyPremises {p : ChainParams} {height : Nat}
    {utxos : UtxoSet} {block : Block} (h : BlockSupplyPremises p height utxos block) :
    totalValue (utxos.applyTxs height block.txs.val)
      ≤ utxos.totalValue + blockSubsidy p.subsidyHalvingInterval height := by
  obtain ⟨spentCoins, hcoins, htail, hnodup, hcover, hamount⟩ := h
  have happly := totalValue_applyTxs_add_le hcoins hnodup
  have hconserve := sum_valueOut_le_of_coinbaseAmount htail hcover hamount
  omega

/-- Apply a list of blocks in order, the first at `height` and each next one
at the following height, each with `UtxoSet.applyTxs`. -/
def UtxoSet.applyBlocks (utxos : UtxoSet) (height : Nat) : List Block → UtxoSet
  | [] => utxos
  | block :: blocks => (utxos.applyTxs height block.txs.val).applyBlocks (height + 1) blocks

namespace Consensus

/-- Every block of a list, the first at `height` and each next one at the
following height, satisfies `BlockSupplyPremises` against the set the blocks
before it produce. -/
def ChainSupplyPremises (p : ChainParams) : UtxoSet → Nat → List Block → Prop
  | _, _, [] => True
  | utxos, height, block :: blocks =>
    BlockSupplyPremises p height utxos block ∧
      ChainSupplyPremises p (utxos.applyTxs height block.txs.val) (height + 1) blocks

end Consensus

/-- After a list of blocks each satisfying `BlockSupplyPremises`, the first
at `height`, the total value of the set is at most its initial total plus
the subsidies of the heights `height` to `height + n - 1`, for `n` blocks. -/
theorem UtxoSet.totalValue_applyBlocks_le {p : ChainParams} :
    ∀ {utxos : UtxoSet} {height : Nat} {blocks : List Block},
      ChainSupplyPremises p utxos height blocks →
      totalValue (utxos.applyBlocks height blocks)
        ≤ utxos.totalValue
          + ∑ k ∈ Finset.range blocks.length, blockSubsidy p.subsidyHalvingInterval (height + k)
  | utxos, height, [], _ => by simp [applyBlocks]
  | utxos, height, block :: blocks, ⟨hblock, hrest⟩ => by
    have hone := totalValue_applyTxs_le_of_supplyPremises hblock
    have ih := totalValue_applyBlocks_le hrest
    rw [applyBlocks, List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_zero] at hone ⊢
    have hshift : ∑ k ∈ Finset.range blocks.length,
        blockSubsidy p.subsidyHalvingInterval (height + (k + 1))
        = ∑ k ∈ Finset.range blocks.length,
          blockSubsidy p.subsidyHalvingInterval (height + 1 + k) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.add_assoc, Nat.add_comm k 1]
    rw [hshift]
    omega

/-- The mainnet subsidies of the heights below any `n` sum to at most
2,099,999,997,690,000 satoshis. -/
theorem Consensus.sum_blockSubsidy_mainnet_le (n : Nat) :
    ∑ h ∈ Finset.range n, blockSubsidy ChainParams.mainnet.subsidyHalvingInterval h
      ≤ 2_099_999_997_690_000 := by
  rw [← sum_blockSubsidy_mainnet (n := max n 6_930_000) (le_max_right _ _)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))

/-- On mainnet, from the empty set, after a list of blocks each satisfying
`BlockSupplyPremises`, the first at any height, the total value of the set
is at most 2,099,999,997,690,000 satoshis, and so below `maxMoney`. -/
theorem UtxoSet.totalValue_applyBlocks_mainnet_lt_maxMoney {height : Nat}
    {blocks : List Block}
    (h : ChainSupplyPremises ChainParams.mainnet ∅ height blocks) :
    totalValue ((∅ : UtxoSet).applyBlocks height blocks) ≤ 2_099_999_997_690_000 ∧
      totalValue ((∅ : UtxoSet).applyBlocks height blocks) < maxMoney := by
  have hbound := totalValue_applyBlocks_le h
  have hempty : totalValue (∅ : UtxoSet) = 0 := rfl
  have hsplit := Finset.sum_range_add
    (blockSubsidy ChainParams.mainnet.subsidyHalvingInterval) height blocks.length
  have htotal := sum_blockSubsidy_mainnet_le (height + blocks.length)
  have hmax : (2_099_999_997_690_000 : Nat) < maxMoney := by
    rw [maxMoney]; norm_num
  omega

end BtcLean
