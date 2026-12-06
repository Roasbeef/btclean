import BtcLean.Consensus.Rule
import BtcLean.Consensus.Limits
import BtcLean.Chainstate.Coin
import BtcLean.Transaction.Tx

/-!
  # The block signature-operation limit

  Bitcoin Core bounds the signature operations a block may contain at two
  points (Bitcoin Core v28.0, `src/validation.cpp`):

  * `CheckBlock` (`:4049-4056`), before any chain state is consulted: the
    sum of every transaction's legacy count (`GetLegacySigOpCount`), times
    `WITNESS_SCALE_FACTOR`, must not exceed `MAX_BLOCK_SIGOPS_COST`;
  * `ConnectBlock` (`:2649-2657`), with the coins each transaction spends:
    the running sum of the transactions' `GetTransactionSigOpCost` must not
    exceed `MAX_BLOCK_SIGOPS_COST` after any transaction
    (`bad-blk-sigops`).

  The `CheckBlock` condition is stated here as a `Rule` over the
  transactions. For the `ConnectBlock` condition this module states only
  the bound on the summed cost, `BlockSigOpCostWithinLimit`; the rule
  `BlockConnects` carries is `connectBlockSigOpCostRule`
  (`Consensus/BlockSigOpsConnect.lean`), which adds that there is one coin
  list per transaction. The sum pairs coin lists with transactions by
  `List.zipWith`, so on its own it ignores transactions without a coin list;
  the connect-time rule's length conjunct is what closes that gap. As with
  `ScriptCheck`, the per-transaction measure is a parameter: the
  definitions take any `SigOpCost` (and legacy count); `Script/SigOps`
  supplies Core's (`Tx.sigOpCost`, `Tx.legacySigOpCount`) and proves the
  `ConnectBlock` bound implies the `CheckBlock` rule for it. The spent coins
  of each transaction are an input: inside a block they include outputs of
  earlier transactions of the same block, which the block fold of
  `Consensus/ConnectBlock.lean` determines (`UtxoSet.blockSpentCoinsCore?`).

  Core checks the running sum after each transaction; since every cost is a
  natural number, the running check passes exactly when the final sum is
  within the limit (`runningSigOpCostWithinLimit_iff`), which is the
  requirement stated here.

  Checked claims:
  * `runningSigOpCostWithinLimit_iff`: Core's running check from a total
    within the limit passes exactly when the total plus the remaining costs
    is within the limit.
  * `blockSigOpCostWithinLimit_iff_running`: the bound on the summed cost
    holds exactly when Core's running check from 0 passes.
  * `not_blockSigOpCostWithinLimit_of_lt`: a summed cost above 80,000 is
    not within the limit.
  * `legacySigOpCountRule_check_eq_false`: a block whose summed legacy count
    times 4 exceeds 80,000 is rejected.
-/

namespace BtcLean

/-- A transaction's signature-operation cost, given the coins it spends in
input order. -/
abbrev SigOpCost := List Coin → Tx → Nat

namespace Consensus

/-- The summed cost of a block's transactions, each with its spent coins. -/
def blockSigOpCost (cost : SigOpCost) (spentCoins : List (List Coin)) (txs : List Tx) : Nat :=
  (List.zipWith cost spentCoins txs).sum

/-- The `ConnectBlock` limit: the summed cost is at most
`maxBlockSigOpsCost`. -/
def BlockSigOpCostWithinLimit (cost : SigOpCost) (spentCoins : List (List Coin))
    (txs : List Tx) : Prop :=
  blockSigOpCost cost spentCoins txs ≤ maxBlockSigOpsCost

/-- Decides `BlockSigOpCostWithinLimit` by comparing numbers. -/
instance instDecidableBlockSigOpCostWithinLimit (cost : SigOpCost)
    (spentCoins : List (List Coin)) (txs : List Tx) :
    Decidable (BlockSigOpCostWithinLimit cost spentCoins txs) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Core's loop (`validation.cpp:2653-2657`): add each cost to the running
total and fail as soon as it exceeds `maxBlockSigOpsCost`. -/
def runningSigOpCostWithinLimit (total : Nat) : List Nat → Bool
  | [] => true
  | cost :: costs =>
    decide (total + cost ≤ maxBlockSigOpsCost) && runningSigOpCostWithinLimit (total + cost) costs

/-- From a total within the limit, Core's running check passes exactly when
the total plus the sum of the remaining costs is within the limit. -/
theorem runningSigOpCostWithinLimit_iff {total : Nat} (h : total ≤ maxBlockSigOpsCost)
    (costs : List Nat) :
    runningSigOpCostWithinLimit total costs = true ↔
      total + costs.sum ≤ maxBlockSigOpsCost := by
  induction costs generalizing total with
  | nil => simpa [runningSigOpCostWithinLimit] using h
  | cons cost costs ih =>
    simp only [runningSigOpCostWithinLimit, Bool.and_eq_true, decide_eq_true_eq,
      List.sum_cons]
    constructor
    · rintro ⟨step, rest⟩
      have := (ih step).mp rest
      omega
    · intro sum
      have step : total + cost ≤ maxBlockSigOpsCost := by omega
      exact ⟨step, (ih step).mpr (by omega)⟩

/-- The summed cost is within the limit exactly when Core's running check
from 0 passes over the transactions' costs. -/
theorem blockSigOpCostWithinLimit_iff_running (cost : SigOpCost)
    (spentCoins : List (List Coin)) (txs : List Tx) :
    BlockSigOpCostWithinLimit cost spentCoins txs ↔
      runningSigOpCostWithinLimit 0 (List.zipWith cost spentCoins txs) = true := by
  rw [runningSigOpCostWithinLimit_iff (Nat.zero_le _), Nat.zero_add]
  rfl

/-- A summed cost above 80,000 is not within the limit. -/
theorem not_blockSigOpCostWithinLimit_of_lt (cost : SigOpCost) {spentCoins : List (List Coin)}
    {txs : List Tx} (h : 80_000 < blockSigOpCost cost spentCoins txs) :
    ¬ BlockSigOpCostWithinLimit cost spentCoins txs := by
  change ¬ blockSigOpCost cost spentCoins txs ≤ maxBlockSigOpsCost
  unfold maxBlockSigOpsCost
  omega

/-- The `CheckBlock` limit: the summed legacy count, times
`witnessScaleFactor`, is at most `maxBlockSigOpsCost`. -/
def LegacySigOpCountWithinLimit (legacyCount : Tx → Nat) (txs : List Tx) : Prop :=
  (txs.map legacyCount).sum * witnessScaleFactor ≤ maxBlockSigOpsCost

/-- Decides `LegacySigOpCountWithinLimit` by comparing numbers. -/
instance instDecidableLegacySigOpCountWithinLimit (legacyCount : Tx → Nat) (txs : List Tx) :
    Decidable (LegacySigOpCountWithinLimit legacyCount txs) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The `CheckBlock` signature-operation rule over a block's transactions. -/
def legacySigOpCountRule (legacyCount : Tx → Nat) : Rule (List Tx) :=
  Rule.ofDecidable (LegacySigOpCountWithinLimit legacyCount)

/-- A block whose summed legacy count, times 4, exceeds 80,000 fails the
rule. -/
theorem legacySigOpCountRule_check_eq_false (legacyCount : Tx → Nat) {txs : List Tx}
    (h : 80_000 < (txs.map legacyCount).sum * 4) :
    (legacySigOpCountRule legacyCount).check txs = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (legacySigOpCountRule legacyCount).check_iff]
  change ¬ (txs.map legacyCount).sum * witnessScaleFactor ≤ maxBlockSigOpsCost
  unfold maxBlockSigOpsCost witnessScaleFactor
  omega

end Consensus

end BtcLean
