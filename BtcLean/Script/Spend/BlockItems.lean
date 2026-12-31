import BtcLean.Consensus.ConnectBlock

/-!
  # The script rule of a block, item by item

  btcd checks a block's scripts in `checkBlockScripts`
  (`blockchain/scriptval.go`): for every transaction of the block, coinbase
  included, `txValidateItems` builds one work item per input whose outpoint
  index is not `0xffffffff`, and every item is checked against the coin the
  block's utxo view holds for its outpoint. This module restates the
  base script rule in that shape for the btcd validator proofs in
  `Verification/Btcd/Blockchain/`. It is the `scripts` conjunct of
  `BlockConnects` when Waystone is inactive (`ChainParams.scriptsRule_inactive`).
  The additional P2MR checks are outside these Go theorems.

  `itemInputs tx` is btcd's enumeration of one transaction's items. Core's
  rule (`Script/Spend/Block.lean`) skips a coinbase-shaped transaction and
  checks every input of the others. The two agree on a coinbase-shaped
  transaction, whose one input carries the null outpoint and so gets no item
  (`itemInputs_eq_nil_of_coinbase`). They agree on any other transaction
  when none of its inputs has outpoint index `0xffffffff`
  (`InputsIndexed`), which btcd's loop skips and Core's checks. That
  hypothesis is not implied by the rule: an input with index `0xffffffff`
  and a txid other than zero passes `CheckTransaction`, and Core rejects it
  only because no coin exists at that outpoint, a fact about the coin set
  (no transaction has 2³² − 1 outputs) rather than about the block.

  The coins differ in where they come from, not in this module. Core reads
  each transaction's coins from its running view
  (`UtxoSet.blockSpentCoinsCore?`); btcd reads every item's coin from the
  one view it passes to `checkBlockScripts`, after `connectTransactions`
  has marked spent entries and added the block's outputs. The statements
  here take Core's coin lists; the Go-side composition states, as a
  hypothesis, that btcd's view gives every input the coin of Core's list.

  Checked claims:
  * `itemInputs_eq_nil_of_coinbase`: a coinbase-shaped transaction has no
    item.
  * `itemInputs_eq_range`: a transaction whose inputs all have outpoint
    index other than `0xffffffff` has an item for every input index.
  * `connectBlockScriptsRule_holds_iff_items`: with one coin list per
    transaction and `InputsIndexed`, the script rule holds exactly when
    every item of every transaction passes `scriptCheck` under the block's
    flags with its transaction's coin list.
  * `scripts_iff_items`: under the same hypothesis on the inputs, the
    base script rule holds exactly when Core's coin
    lists exist and every item passes, and
    `scripts_iff_items_of_blockSpentCoinsCore?_eq_some`: given Core's coin
    lists, exactly when every item passes with them.
-/

namespace BtcLean.Script

open Consensus

/-- The input indices of `tx` that btcd's `txValidateItems` gives a work
item, in input order: those whose outpoint index is not `0xffffffff`. -/
def itemInputs (tx : Tx) : List Nat :=
  (List.range tx.body.inputs.val.length).filter fun i =>
    match tx.body.inputs.val[i]? with
    | some inp => inp.prevout.vout != 0xffffffff
    | none => false

/-- Every transaction of `txs` that is not coinbase-shaped has no input
whose outpoint index is `0xffffffff`. -/
def InputsIndexed (txs : List Tx) : Prop :=
  ∀ tx ∈ txs, ¬ tx.Coinbase → ∀ inp ∈ tx.body.inputs.val, inp.prevout.vout ≠ 0xffffffff

/-- A coinbase-shaped transaction has no item: its one input carries the
null outpoint, whose index is `0xffffffff`. -/
theorem itemInputs_eq_nil_of_coinbase {tx : Tx} (h : tx.Coinbase) : itemInputs tx = [] := by
  unfold Tx.Coinbase at h
  unfold itemInputs
  split at h
  · rename_i input hinputs
    rw [hinputs]
    simp [h, OutPoint.null]
  · exact h.elim

/-- A transaction whose inputs all have an outpoint index other than
`0xffffffff` has an item for every input index, in order. -/
theorem itemInputs_eq_range {tx : Tx}
    (h : ∀ inp ∈ tx.body.inputs.val, inp.prevout.vout ≠ 0xffffffff) :
    itemInputs tx = List.range tx.body.inputs.val.length := by
  unfold itemInputs
  rw [List.filter_eq_self]
  intro i hi
  rw [List.mem_range] at hi
  rw [List.getElem?_eq_getElem hi]
  simpa using h _ (List.getElem_mem hi)

/-- For a transaction of a block satisfying `InputsIndexed`, Core's
per-transaction requirement (if the transaction is not coinbase-shaped,
every input passes) is the requirement that every item passes. -/
theorem forall_lt_iff_forall_itemInputs {txs : List Tx} (hidx : InputsIndexed txs) {tx : Tx}
    (htx : tx ∈ txs) (P : Nat → Prop) :
    (¬ tx.Coinbase → ∀ i < tx.body.inputs.val.length, P i) ↔ ∀ i ∈ itemInputs tx, P i := by
  by_cases hcb : tx.Coinbase
  · simp [hcb, itemInputs_eq_nil_of_coinbase hcb]
  · simp [hcb, itemInputs_eq_range (hidx tx htx hcb)]

/-- With one coin list per transaction and no input of a non-coinbase
transaction at outpoint index `0xffffffff`, the block's script rule holds
exactly when, for every transaction paired with its coin list, every input
index btcd gives an item passes `scriptCheck` under the flags of the block's
height and header hash with that coin list. -/
theorem connectBlockScriptsRule_holds_iff_items (p : ScriptFlagParams) (height : Nat)
    {spentCoins : List (List Coin)} {block : Block}
    (hlen : spentCoins.length = block.txs.val.length) (hidx : InputsIndexed block.txs.val) :
    (connectBlockScriptsRule p height).Holds (spentCoins, block) ↔
      ∀ coins tx, (coins, tx) ∈ spentCoins.zip block.txs.val → ∀ i ∈ itemInputs tx,
        scriptCheck (p.blockScriptFlags height block.header.hash) coins i tx = true := by
  rw [connectBlockScriptsRule_holds_iff]
  simp only [hlen, true_and]
  refine forall_congr' fun coins => forall_congr' fun tx => forall_congr' fun hmem => ?_
  exact forall_lt_iff_forall_itemInputs hidx (List.of_mem_zip hmem).2 _

/-- Under `InputsIndexed` for the block's transactions, the base script
rule holds exactly when Core's coin lists for the
block exist and, for every transaction paired with its coin list, every
input index btcd gives an item passes `scriptCheck` under the flags of the
state's height and the header hash. -/
theorem scripts_iff_items (params : ChainParams) (s : ChainState) (b : Block)
    (hidx : InputsIndexed b.txs.val) :
    (Rule.onCoins (fun s => connectBlockScriptsRule params.scriptFlags s.height)
        fun input => input.2).Holds (connectInput s b) ↔
      ∃ spentCoins, s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spentCoins ∧
        ∀ coins tx, (coins, tx) ∈ spentCoins.zip b.txs.val → ∀ i ∈ itemInputs tx,
          scriptCheck (params.scriptFlags.blockScriptFlags s.height b.header.hash) coins i tx =
            true := by
  change (∃ spentCoins ∈ s.utxos.blockSpentCoinsCore? s.height b.txs.val, _) ↔ _
  refine exists_congr fun spentCoins => ?_
  constructor
  · rintro ⟨hsome, hholds⟩
    have hlen := (UtxoSet.blockSpentCoinsCore?_eq_some_iff.mp hsome).1
    exact ⟨hsome, (connectBlockScriptsRule_holds_iff_items _ _ hlen hidx).mp hholds⟩
  · rintro ⟨hsome, hitems⟩
    have hlen := (UtxoSet.blockSpentCoinsCore?_eq_some_iff.mp hsome).1
    exact ⟨hsome, (connectBlockScriptsRule_holds_iff_items _ _ hlen hidx).mpr hitems⟩

/-- Given Core's coin lists `spentCoins` for the block and `InputsIndexed`
for its transactions, the base script rule holds exactly
when, for every transaction paired with its coin list, every input index
btcd gives an item passes `scriptCheck` under the flags of the state's height
and the header hash. -/
theorem scripts_iff_items_of_blockSpentCoinsCore?_eq_some (params : ChainParams)
    (s : ChainState) (b : Block) {spentCoins : List (List Coin)}
    (hcoins : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spentCoins)
    (hidx : InputsIndexed b.txs.val) :
    (Rule.onCoins (fun s => connectBlockScriptsRule params.scriptFlags s.height)
        fun input => input.2).Holds (connectInput s b) ↔
      ∀ coins tx, (coins, tx) ∈ spentCoins.zip b.txs.val → ∀ i ∈ itemInputs tx,
        scriptCheck (params.scriptFlags.blockScriptFlags s.height b.header.hash) coins i tx =
          true := by
  rw [scripts_iff_items params s b hidx]
  constructor
  · rintro ⟨spentCoins', hsome, hitems⟩
    rw [hcoins, Option.some.injEq] at hsome
    exact hsome ▸ hitems
  · exact fun hitems => ⟨spentCoins, hcoins, hitems⟩

end BtcLean.Script
