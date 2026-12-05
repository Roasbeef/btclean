import BtcLean.Block.Weight
import BtcLean.Consensus.CheckTransaction
import BtcLean.Consensus.BlockSigOps
import BtcLean.Consensus.Rule.Composition
import BtcLean.Script.SigOps.Transaction
/-!
  # The block's size, coinbase and transaction rules

  The checks of `CheckBlock` that read only the block (Bitcoin Core v28.0,
  `src/validation.cpp:3999-4062`), apart from the header and merkle checks,
  together with the weight check of `ContextualCheckBlock`
  (`validation.cpp:4270-4271`):

  * `bad-blk-length` (`:4028-4029`): the block has a transaction, the
    transaction count times `WITNESS_SCALE_FACTOR` is at most
    `MAX_BLOCK_WEIGHT`, and the stripped size times `WITNESS_SCALE_FACTOR`
    is at most `MAX_BLOCK_WEIGHT`. All three clauses are stated as Core
    writes them (`blockLengthRule`).
  * `bad-cb-missing` (`:4032-4033`): the first transaction is a coinbase
    (`coinbaseFirstRule`).
  * `bad-cb-multiple` (`:4034-4036`): no later transaction is a coinbase
    (`coinbaseUniqueRule`).
  * `CheckTransaction` on every transaction (`:4040-4049`,
    `checkTransactionsRule`).
  * `bad-blk-sigops` (`:4050-4056`): the existing `legacySigOpCountRule`
    with Core's `Tx.legacySigOpCount`, unchanged, over the transaction list
    (`legacySigOpsRule`).
  * `bad-blk-weight` (`:4270-4271`): the weight is at most
    `MAX_BLOCK_WEIGHT` (`blockWeightRule`). Core checks it in
    `ContextualCheckBlock` at every height, after the witness commitment.

  `checkBlockRule` is the bundle of the five `CheckBlock` rules, in Core's
  order. Each rule has a `_check_iff` theorem stating what its checker
  accepts.

  Which clauses imply which: the weight bound implies the stripped-size
  clause of `bad-blk-length` (`Block.strippedSize_bound_of_weight_le`), and
  the stripped-size clause implies the transaction-count clause
  (`Block.length_bound_of_strippedSize_bound`). So once `bad-blk-weight` is
  also required, the only clause of `bad-blk-length` that adds a
  requirement is the non-empty one (`Block.lengthWithinLimits_of_weight_le`).
  The converse does not hold: the stripped-size clause does not bound the
  witness bytes, which the weight counts. Core checks `bad-blk-length`
  first, in `CheckBlock`, before the witness commitment has been checked;
  the rules here keep both so that each Core reject string has its rule.

  On the coinbase and transaction rules: `Tx.WellFormed` and
  `Tx.CoinbaseWellFormed` are the two halves of `CheckTransaction`.
  `Block.coinbaseTransactions_iff` proves that Core's three checks together
  (first transaction a coinbase, no later coinbase, `CheckTransaction` on
  all) hold exactly when the block is a `CoinbaseWellFormed` transaction
  followed by `WellFormed` transactions.

  Checked claims:

  * `blockLengthRule_check_iff`, `blockWeightRule_check_iff`,
    `coinbaseFirstRule_check_iff`, `coinbaseUniqueRule_check_iff`,
    `checkTransactionsRule_check_iff`, `legacySigOpsRule_check_iff`: each
    rule accepts exactly the blocks satisfying the stated condition.
  * `Block.coinbaseTransactions_iff`: the first transaction is a coinbase,
    no later one is, and every transaction passes `CheckTransaction`, exactly
    when the transactions are a `CoinbaseWellFormed` transaction followed by
    `WellFormed` transactions.
  * `Block.strippedSize_bound_of_weight_le`: a weight of at most
    `MAX_BLOCK_WEIGHT` bounds the stripped size times 4 by `MAX_BLOCK_WEIGHT`.
  * `Block.length_bound_of_strippedSize_bound`: that stripped-size bound
    bounds the transaction count times 4 by `MAX_BLOCK_WEIGHT`.
  * `Block.lengthWithinLimits_of_weight_le`: a block with a transaction and
    a weight within the limit passes `bad-blk-length`.
  * `checkBlockRule_check_iff`: the `CheckBlock` bundle accepts exactly the
    blocks passing all five rules.
-/

namespace BtcLean

open Consensus

/-- The `bad-blk-length` condition, as Core writes it (`validation.cpp:4028`):
the block has a transaction, the transaction count times
`WITNESS_SCALE_FACTOR` is at most `MAX_BLOCK_WEIGHT`, and the stripped size
times `WITNESS_SCALE_FACTOR` is at most `MAX_BLOCK_WEIGHT`. -/
def Block.LengthWithinLimits (b : Block) : Prop :=
  b.txs.val ≠ []
    ∧ b.txs.val.length * witnessScaleFactor ≤ maxBlockWeight
    ∧ b.strippedSize * witnessScaleFactor ≤ maxBlockWeight

/-- Decide the `bad-blk-length` condition. -/
instance instDecidableLengthWithinLimits : DecidablePred Block.LengthWithinLimits :=
  fun _ => by unfold Block.LengthWithinLimits; infer_instance

/-- The `bad-blk-weight` condition (`validation.cpp:4270`): the weight is at
most `MAX_BLOCK_WEIGHT`. -/
def Block.WeightWithinLimit (b : Block) : Prop :=
  b.weight ≤ maxBlockWeight

/-- Decide the `bad-blk-weight` condition. -/
instance instDecidableWeightWithinLimit : DecidablePred Block.WeightWithinLimit :=
  fun _ => by unfold Block.WeightWithinLimit; infer_instance

/-- The `bad-cb-missing` condition (`validation.cpp:4032`): the block has a
first transaction and it is a coinbase. -/
def Block.FirstIsCoinbase (b : Block) : Prop :=
  match b.txs.val with
  | tx :: _ => tx.Coinbase
  | [] => False

/-- Decide the `bad-cb-missing` condition. -/
instance instDecidableFirstIsCoinbase : DecidablePred Block.FirstIsCoinbase :=
  fun b => by
    unfold Block.FirstIsCoinbase
    split <;> infer_instance

/-- The `bad-cb-multiple` condition (`validation.cpp:4034-4036`): no
transaction after the first is a coinbase. -/
def Block.NoLaterCoinbase (b : Block) : Prop :=
  ∀ tx ∈ b.txs.val.drop 1, ¬ tx.Coinbase

/-- Decide the `bad-cb-multiple` condition. -/
instance instDecidableNoLaterCoinbase : DecidablePred Block.NoLaterCoinbase :=
  fun _ => by unfold Block.NoLaterCoinbase; infer_instance

/-- Every transaction of the block passes `CheckTransaction`
(`validation.cpp:4040-4049`). -/
def Block.AllCheckTransaction (b : Block) : Prop :=
  ∀ tx ∈ b.txs.val, tx.CheckTransaction

/-- Decide whether every transaction passes `CheckTransaction`. -/
instance instDecidableAllCheckTransaction : DecidablePred Block.AllCheckTransaction :=
  fun _ => by unfold Block.AllCheckTransaction; infer_instance

namespace Consensus

/-- The `bad-blk-length` rule. -/
def blockLengthRule : Rule Block := Rule.ofDecidable Block.LengthWithinLimits

/-- The `bad-blk-weight` rule. -/
def blockWeightRule : Rule Block := Rule.ofDecidable Block.WeightWithinLimit

/-- The `bad-cb-missing` rule. -/
def coinbaseFirstRule : Rule Block := Rule.ofDecidable Block.FirstIsCoinbase

/-- The `bad-cb-multiple` rule. -/
def coinbaseUniqueRule : Rule Block := Rule.ofDecidable Block.NoLaterCoinbase

/-- `CheckTransaction` on every transaction, as a block rule. -/
def checkTransactionsRule : Rule Block := Rule.ofDecidable Block.AllCheckTransaction

/-- The `CheckBlock` signature-operation rule (`bad-blk-sigops`): the existing
`legacySigOpCountRule` with Core's legacy count, read on the block's
transactions. -/
def legacySigOpsRule : Rule Block :=
  Rule.contramap (fun b : Block => b.txs.val) (legacySigOpCountRule Tx.legacySigOpCount)

/-- The block-only checks of `CheckBlock` after the merkle check, in Core's
order: `bad-blk-length`, `bad-cb-missing`, `bad-cb-multiple`,
`CheckTransaction` on every transaction, and `bad-blk-sigops`. -/
def checkBlockRule : Rule Block :=
  Rule.all [blockLengthRule, coinbaseFirstRule, coinbaseUniqueRule,
    checkTransactionsRule, legacySigOpsRule]

/-- The `bad-blk-length` rule accepts a block exactly when it has a
transaction, its transaction count times 4 is at most 4,000,000, and its
stripped size times 4 is at most 4,000,000. -/
theorem blockLengthRule_check_iff (b : Block) :
    blockLengthRule.check b = true ↔
      b.txs.val ≠ [] ∧ b.txs.val.length * 4 ≤ 4_000_000 ∧ b.strippedSize * 4 ≤ 4_000_000 :=
  blockLengthRule.check_iff b

/-- The `bad-blk-weight` rule accepts a block exactly when three times its
stripped size plus its total size is at most 4,000,000. -/
theorem blockWeightRule_check_iff (b : Block) :
    blockWeightRule.check b = true ↔ b.strippedSize * 3 + b.size ≤ 4_000_000 :=
  blockWeightRule.check_iff b

/-- The `bad-cb-missing` rule accepts a block exactly when it has a first
transaction and that transaction is a coinbase. -/
theorem coinbaseFirstRule_check_iff (b : Block) :
    coinbaseFirstRule.check b = true ↔ ∃ tx ∈ b.txs.val.head?, tx.Coinbase := by
  rw [coinbaseFirstRule.check_iff]
  change b.FirstIsCoinbase ↔ _
  unfold Block.FirstIsCoinbase
  split <;> simp_all

/-- The `bad-cb-multiple` rule accepts a block exactly when no transaction
after the first is a coinbase. -/
theorem coinbaseUniqueRule_check_iff (b : Block) :
    coinbaseUniqueRule.check b = true ↔ ∀ tx ∈ b.txs.val.drop 1, ¬ tx.Coinbase :=
  coinbaseUniqueRule.check_iff b

/-- The transaction rule accepts a block exactly when every transaction
passes `CheckTransaction`. -/
theorem checkTransactionsRule_check_iff (b : Block) :
    checkTransactionsRule.check b = true ↔ ∀ tx ∈ b.txs.val, tx.CheckTransaction :=
  checkTransactionsRule.check_iff b

/-- The signature-operation rule accepts a block exactly when the sum of its
transactions' legacy signature-operation counts, times 4, is at most 80,000. -/
theorem legacySigOpsRule_check_iff (b : Block) :
    legacySigOpsRule.check b = true ↔
      (b.txs.val.map Tx.legacySigOpCount).sum * 4 ≤ 80_000 :=
  (legacySigOpCountRule Tx.legacySigOpCount).check_iff b.txs.val

/-- The `CheckBlock` bundle accepts a block exactly when it passes
`bad-blk-length`, `bad-cb-missing`, `bad-cb-multiple`, `CheckTransaction` on
every transaction, and `bad-blk-sigops`. -/
theorem checkBlockRule_check_iff (b : Block) :
    checkBlockRule.check b = true ↔
      b.LengthWithinLimits ∧ b.FirstIsCoinbase ∧ b.NoLaterCoinbase
        ∧ b.AllCheckTransaction
        ∧ LegacySigOpCountWithinLimit Tx.legacySigOpCount b.txs.val := by
  rw [checkBlockRule.check_iff]
  simp only [checkBlockRule, Rule.all, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  rfl

end Consensus

/-- The first transaction is a coinbase, no later transaction is one, and
every transaction passes `CheckTransaction`, exactly when the block's
transactions are a transaction satisfying `CoinbaseWellFormed` followed by
transactions satisfying `WellFormed`. -/
theorem Block.coinbaseTransactions_iff (b : Block) :
    b.FirstIsCoinbase ∧ b.NoLaterCoinbase ∧ b.AllCheckTransaction ↔
      ∃ coinbase rest, b.txs.val = coinbase :: rest
        ∧ coinbase.CoinbaseWellFormed ∧ ∀ tx ∈ rest, tx.WellFormed := by
  unfold Block.FirstIsCoinbase Block.NoLaterCoinbase Block.AllCheckTransaction
  cases b.txs.val with
  | nil => simp
  | cons coinbase rest =>
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hcb, hlater, hcheck, hrest⟩
      refine ⟨coinbase, rest, rfl, ?_, fun tx htx => ?_⟩
      · have := (Tx.checkTransaction_iff coinbase).mp hcheck
        simpa [hcb] using this
      · have := (Tx.checkTransaction_iff tx).mp (hrest tx htx)
        simpa [hlater tx htx] using this
    · rintro ⟨cb, rest', heq, hcb, hrest⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      refine ⟨hcb.coinbase, fun tx htx => (hrest tx htx).not_coinbase, ?_, fun tx htx => ?_⟩
      · exact (Tx.checkTransaction_iff coinbase).mpr (by simp [hcb.coinbase, hcb])
      · have hnot := (hrest tx htx).not_coinbase
        exact (Tx.checkTransaction_iff tx).mpr (by simp [hnot, hrest tx htx])

/-- A block whose weight is at most `MAX_BLOCK_WEIGHT` has a stripped size
whose weight-unit measure, times `WITNESS_SCALE_FACTOR`, is at most
`MAX_BLOCK_WEIGHT`: the weight is three times the stripped size plus the
total size, and the total size is at least the stripped size. -/
theorem Block.strippedSize_bound_of_weight_le {b : Block} (h : b.WeightWithinLimit) :
    b.strippedSize * witnessScaleFactor ≤ maxBlockWeight := by
  have hle := Block.strippedSize_le_size b
  unfold Block.WeightWithinLimit Block.weight at h
  unfold witnessScaleFactor
  omega

/-- A stripped size within the `bad-blk-length` bound bounds the transaction
count the same way: the transaction count times `WITNESS_SCALE_FACTOR` is at
most `MAX_BLOCK_WEIGHT`, because every transaction adds at least one byte to
the stripped size. -/
theorem Block.length_bound_of_strippedSize_bound {b : Block}
    (h : b.strippedSize * witnessScaleFactor ≤ maxBlockWeight) :
    b.txs.val.length * witnessScaleFactor ≤ maxBlockWeight := by
  have hle := Block.length_le_strippedSize b
  unfold witnessScaleFactor at h ⊢
  omega

/-- A block with at least one transaction whose weight is at most
`MAX_BLOCK_WEIGHT` passes `bad-blk-length`: under the weight rule, only the
non-empty clause of `bad-blk-length` adds a requirement. -/
theorem Block.lengthWithinLimits_of_weight_le {b : Block} (hne : b.txs.val ≠ [])
    (h : b.WeightWithinLimit) : b.LengthWithinLimits :=
  have hstripped := Block.strippedSize_bound_of_weight_le h
  ⟨hne, Block.length_bound_of_strippedSize_bound hstripped, hstripped⟩

end BtcLean
