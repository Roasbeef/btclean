import BtcLean.Script.SigOps.Block
import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Consensus.Activation.ScriptFlags
import BtcLean.Block.Block
import BtcLean.Block.BlockHash
/-!
  # The signature-operation cost limit at connect time

  `Consensus/BlockSigOps.lean` states `ConnectBlock`'s signature-operation
  limit (`bad-blk-sigops`, Bitcoin Core v28.0, `src/validation.cpp:2649-2657`)
  as `blockSigOpCostRule`, over a pair of coin lists and transactions that it
  combines with `List.zipWith`. When the coin lists are fewer than the
  transactions, `zipWith` drops the unpaired transactions, so their cost is
  never counted (`blockSigOpCostRule_holds_nil`: with no coin lists every
  block passes). That rule is left unchanged.

  Here the rule is restated as `ConnectBlock` evaluates it: the per-
  transaction cost is Core's `GetTransactionSigOpCost` (`Tx.sigOpCost`)
  under the block's script flags (`GetBlockScriptFlags`,
  `ScriptFlagParams.blockScriptFlags` at the block's height and header hash,
  `validation.cpp:2588`), the coin-list form requires one coin list per
  transaction, and the UTXO form computes the coin lists with
  `UtxoSet.blockSpentCoins?`, which gives one list per transaction whenever
  it succeeds. On lists of equal length both are the existing rule with
  Core's cost.

  Checked claims:

  * `blockSigOpCostRule_holds_nil`: the existing rule holds for any
    transactions when no coin list is given.
  * `connectBlockSigOpCostRule_holds_iff`: the connect-time rule over coin
    lists holds exactly when there is one coin list per transaction and the
    summed cost under the block's flags is at most 80,000.
  * `connectBlockSigOpCostRule_holds_iff_of_length_eq`: on one coin list per
    transaction it is the existing rule with Core's cost under the block's
    flags.
  * `connectBlockSigOpCostRule_check_eq_false_of_length_ne`: with a
    different number of coin lists and transactions it fails.
  * `connectBlockSigOpCostUtxoRule_holds_iff_of_eq_some`: when the coin
    lists computed from the set are `spentCoins`, the rule over (UTXO set,
    block) is the existing rule on `spentCoins` with Core's cost under the
    block's flags, and also the connect-time coin-list rule on `spentCoins`.
  * `connectBlockSigOpCostUtxoRule_check_eq_false_of_eq_none`: when a coin
    is missing, the rule over (UTXO set, block) fails.
  * `legacySigOpCountRule_holds_of_connectBlockSigOpCostUtxoRule`: a block
    that passes the rule over (UTXO set, block) passes the `CheckBlock`
    legacy count rule.
-/

namespace BtcLean.Consensus

open Script

/-- With no coin lists, the existing connect-time rule holds for any
transactions: `zipWith` pairs nothing, so nothing is counted. -/
theorem blockSigOpCostRule_holds_nil (cost : SigOpCost) (txs : List Tx) :
    (blockSigOpCostRule cost).Holds ([], txs) := by
  change blockSigOpCost cost [] txs ≤ maxBlockSigOpsCost
  simp [blockSigOpCost]

/-- The connect-time signature-operation requirement for a block at
`height` under the parameters `p`: one coin list per transaction, and the
summed `GetTransactionSigOpCost` under the block's flags is at most
`maxBlockSigOpsCost`. -/
def ConnectBlockSigOpCostWithinLimit (p : ScriptFlagParams) (height : Nat)
    (spentCoins : List (List Coin)) (block : Block) : Prop :=
  spentCoins.length = block.txs.val.length ∧
    BlockSigOpCostWithinLimit (coreSigOpCost (p.blockScriptFlags height block.header.hash))
      spentCoins block.txs.val

/-- Decides `ConnectBlockSigOpCostWithinLimit` by comparing numbers. -/
instance instDecidableConnectBlockSigOpCostWithinLimit (p : ScriptFlagParams) (height : Nat)
    (spentCoins : List (List Coin)) (block : Block) :
    Decidable (ConnectBlockSigOpCostWithinLimit p height spentCoins block) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The connect-time signature-operation rule for a block at `height` under
the parameters `p`, over (coins spent by each transaction, block). -/
def connectBlockSigOpCostRule (p : ScriptFlagParams) (height : Nat) :
    Rule (List (List Coin) × Block) :=
  Rule.ofDecidable fun input => ConnectBlockSigOpCostWithinLimit p height input.1 input.2

/-- The connect-time rule holds exactly when there is one coin list per
transaction and the summed cost of the block's transactions under the flags
of its height and header hash is at most 80,000. -/
theorem connectBlockSigOpCostRule_holds_iff (p : ScriptFlagParams) (height : Nat)
    (spentCoins : List (List Coin)) (block : Block) :
    (connectBlockSigOpCostRule p height).Holds (spentCoins, block) ↔
      spentCoins.length = block.txs.val.length ∧
        blockSigOpCost (coreSigOpCost (p.blockScriptFlags height block.header.hash))
          spentCoins block.txs.val ≤ 80_000 :=
  Iff.rfl

/-- On one coin list per transaction, the connect-time rule holds exactly
when the existing rule holds with Core's cost under the block's flags. -/
theorem connectBlockSigOpCostRule_holds_iff_of_length_eq (p : ScriptFlagParams)
    (height : Nat) {spentCoins : List (List Coin)} {block : Block}
    (hlen : spentCoins.length = block.txs.val.length) :
    (connectBlockSigOpCostRule p height).Holds (spentCoins, block) ↔
      (blockSigOpCostRule (coreSigOpCost (p.blockScriptFlags height block.header.hash))).Holds
        (spentCoins, block.txs.val) :=
  ⟨fun h => h.2, fun h => ⟨hlen, h⟩⟩

/-- With a different number of coin lists and transactions, the connect-time
rule fails. -/
theorem connectBlockSigOpCostRule_check_eq_false_of_length_ne (p : ScriptFlagParams)
    (height : Nat) {spentCoins : List (List Coin)} {block : Block}
    (hlen : spentCoins.length ≠ block.txs.val.length) :
    (connectBlockSigOpCostRule p height).check (spentCoins, block) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (connectBlockSigOpCostRule p height).check_iff]
  exact fun h => hlen h.1

/-- The connect-time signature-operation rule for a block at `height` under
the parameters `p`, over (UTXO set before the block, block): the coin lists
come from `UtxoSet.blockSpentCoins?`, and the rule fails when a coin is
missing. -/
def connectBlockSigOpCostUtxoRule (p : ScriptFlagParams) (height : Nat) :
    Rule (UtxoSet × Block) :=
  Rule.ofDecidable fun input =>
    ∃ spentCoins ∈ input.1.blockSpentCoins? height input.2.txs.val,
      ConnectBlockSigOpCostWithinLimit p height spentCoins input.2

/-- When the coin lists computed from the set are `spentCoins`, the rule over
(UTXO set, block) holds exactly when the existing rule holds on `spentCoins`
and the block's transactions with Core's cost under the block's flags, and
exactly when the connect-time coin-list rule holds on `spentCoins`. -/
theorem connectBlockSigOpCostUtxoRule_holds_iff_of_eq_some (p : ScriptFlagParams)
    (height : Nat) {utxos : UtxoSet} {block : Block} {spentCoins : List (List Coin)}
    (h : utxos.blockSpentCoins? height block.txs.val = some spentCoins) :
    ((connectBlockSigOpCostUtxoRule p height).Holds (utxos, block) ↔
        (blockSigOpCostRule (coreSigOpCost (p.blockScriptFlags height block.header.hash))).Holds
          (spentCoins, block.txs.val)) ∧
      ((connectBlockSigOpCostUtxoRule p height).Holds (utxos, block) ↔
        (connectBlockSigOpCostRule p height).Holds (spentCoins, block)) := by
  have hlen := (UtxoSet.blockSpentCoins?_eq_some_iff.mp h).1
  have hutxo : (connectBlockSigOpCostUtxoRule p height).Holds (utxos, block) ↔
      (connectBlockSigOpCostRule p height).Holds (spentCoins, block) := by
    change (∃ s ∈ utxos.blockSpentCoins? height block.txs.val, _) ↔ _
    rw [h]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    exact Iff.rfl
  exact ⟨hutxo.trans (connectBlockSigOpCostRule_holds_iff_of_length_eq p height hlen), hutxo⟩

/-- When some coin a block spends is missing from the set as updated by the
transactions before it, the rule over (UTXO set, block) fails. -/
theorem connectBlockSigOpCostUtxoRule_check_eq_false_of_eq_none (p : ScriptFlagParams)
    (height : Nat) {utxos : UtxoSet} {block : Block}
    (h : utxos.blockSpentCoins? height block.txs.val = none) :
    (connectBlockSigOpCostUtxoRule p height).check (utxos, block) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (connectBlockSigOpCostUtxoRule p height).check_iff]
  change ¬ ∃ s ∈ utxos.blockSpentCoins? height block.txs.val, _
  rw [h]
  simp

/-- A block that passes the connect-time rule over (UTXO set, block) passes
the `CheckBlock` legacy signature-operation count rule. -/
theorem legacySigOpCountRule_holds_of_connectBlockSigOpCostUtxoRule (p : ScriptFlagParams)
    (height : Nat) {utxos : UtxoSet} {block : Block}
    (h : (connectBlockSigOpCostUtxoRule p height).Holds (utxos, block)) :
    (legacySigOpCountRule Tx.legacySigOpCount).Holds block.txs.val := by
  obtain ⟨spentCoins, hmem, hlen, hwithin⟩ := h
  exact legacySigOpCountRule_holds_of_blockSigOpCostRule _ hlen hwithin

end BtcLean.Consensus
