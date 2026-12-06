import BtcLean.Consensus.BlockReward
import BtcLean.Consensus.BlockCoreView
import Tests.BlockScripts

/-!
  # Block fees and the coinbase amount

  `#guard`s for `Consensus/BlockReward.lean`, on mainnet block 170 and on
  hand-built blocks that reuse block 170's header and the `OP_TRUE` spends
  of `Tests/BlockScripts.lean`. The coin-list rules run on the coin lists of
  Core's running view, `UtxoSet.blockSpentCoinsCore?`, as `BlockConnects`
  applies them, and a block whose view has no coin lists fails.

  Cases:
  * block 170 at height 170, from the set holding the coin its payment
    spends: the payment pays 10 BTC and 40 BTC from a 50 BTC coin, so the
    block's fees are zero; the coinbase claims 50 BTC, which is the subsidy
    at height 170; both rules pass;
  * a coinbase claiming the subsidy plus exactly the fees of the block's two
    spends (10,000 satoshis each) passes `bad-cb-amount`, and one satoshi
    more fails it;
  * one spend whose fee is `maxMoney + 1` fails
    `bad-txns-accumulated-fee-outofrange`;
  * two spends whose fees are each within `maxMoney` but whose sum is not
    also fail it: the per-transaction `bad-txns-fee-outofrange` check
    passes for each, and only the accumulated check rejects the block;
  * a missing coin leaves Core's running view without coin lists, so both
    rules fail;
  * a coin-list rule given fewer coin lists than transactions fails.
-/

namespace Tests.BlockReward

open BtcLean BtcLean.Consensus Tests.BlockScripts Tests.ScriptSpend

set_option linter.hashCommand false

/-! ## Block 170 -/

-- From the set holding the coin the payment spends, block 170's fees are
-- zero, the coinbase claims 50 BTC, the subsidy at height 170 is 50 BTC, and
-- both rules pass.
#guard (do
  let block ← block170
  let utxos ← block170Utxos
  let spentCoins ← utxos.blockSpentCoinsCore? 170 block.txs.val
  pure (blockFees spentCoins block.txs.val, coinbaseValueOut block,
    blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 170,
    blockFeesRule.check (spentCoins, block.txs.val),
    (coinbaseAmountRule ChainParams.mainnet 170).check (spentCoins, block)))
  == some (0, 5_000_000_000, 5_000_000_000, true, true)

-- The payment's coin is worth exactly its two outputs.
#guard (do
  let block ← block170
  let utxos ← block170Utxos
  let payment ← block.txs.val[1]?
  let coins ← payment.spentCoins? utxos
  pure (coinsValue coins, payment.valueOut, txFee coins payment))
  == some (5_000_000_000, 5_000_000_000, 0)

-- From the empty set the payment's coin is missing, Core's running view has
-- no coin lists, and both rules fail.
#guard (block170.map fun block =>
  (((∅ : UtxoSet).blockSpentCoinsCore? 170 block.txs.val).any fun spentCoins =>
      blockFeesRule.check (spentCoins, block.txs.val),
    ((∅ : UtxoSet).blockSpentCoinsCore? 170 block.txs.val).any fun spentCoins =>
      (coinbaseAmountRule ChainParams.mainnet 170).check (spentCoins, block)))
  == some (false, false)

/-! ## The coinbase amount -/

/-- A coinbase-shaped transaction paying `value` satoshis to `OP_TRUE`. -/
def coinbasePaying (value : Nat) : Option Tx := creditingTx opTrue value

/-- The hand-built block at height 170: block 170's header, a coinbase
paying `value`, then the parent (50,000 to 40,000 satoshis) and the child
(40,000 to 30,000 satoshis) of `Tests/BlockScripts.lean`. -/
def rewardBlock (value : Nat) : Option Block := do
  let (block, _, parent, child) ← inBlockParts
  let coinbase ← coinbasePaying value
  withTxs block [coinbase, parent, child]

/-- The two rules' verdicts on `rewardBlock value` over the coin lists of
Core's running view from `fundingUtxos`. -/
def rewardVerdicts (value : Nat) : Option (Nat × Bool × Bool) := do
  let block ← rewardBlock value
  let spentCoins ← fundingUtxos.blockSpentCoinsCore? 170 block.txs.val
  pure (blockFees spentCoins block.txs.val,
    blockFeesRule.check (spentCoins, block.txs.val),
    (coinbaseAmountRule ChainParams.mainnet 170).check (spentCoins, block))

-- The fees are 20,000 satoshis. Claiming the subsidy plus the fees passes;
-- one satoshi more fails `bad-cb-amount`.
#guard rewardVerdicts (5_000_000_000 + 20_000) == some (20_000, true, true)
#guard rewardVerdicts (5_000_000_000 + 20_001) == some (20_000, true, false)
#guard rewardVerdicts 0 == some (20_000, true, true)

-- After the first halving the same claim is too much.
#guard (do
  let block ← rewardBlock (5_000_000_000 + 20_000)
  let spentCoins ← fundingUtxos.blockSpentCoinsCore? 210000 block.txs.val
  pure ((coinbaseAmountRule ChainParams.mainnet 210000).check (spentCoins, block)))
  == some false

-- The coin-list rules need one coin list per transaction.
#guard (do
  let block ← rewardBlock 0
  pure ((coinbaseAmountRule ChainParams.mainnet 170).check ([[]], block),
    blockFeesRule.check ([[]], block.txs.val)))
  == some (false, false)

/-! ## The accumulated fees -/

/-- A second made-up funding outpoint. -/
def fundingOutPoint₂ : OutPoint := ⟨⟨List.replicate 32 0x22, by simp⟩, 0⟩

/-- A set holding an `OP_TRUE` coin of `value₁` satoshis at
`fundingOutPoint` and one of `value₂` satoshis at `fundingOutPoint₂`. -/
def feeUtxos (value₁ value₂ : Nat) : UtxoSet :=
  ((∅ : UtxoSet).insert fundingOutPoint
    ⟨⟨UInt64.ofNat value₁, ⟨opTrue, by decide⟩⟩, ⟨100, false⟩⟩).insert fundingOutPoint₂
    ⟨⟨UInt64.ofNat value₂, ⟨opTrue, by decide⟩⟩, ⟨100, false⟩⟩

/-- The verdicts on a block of a zero-value coinbase and transactions
spending the funding coins entirely to fees, from `feeUtxos value₁ value₂`:
the per-transaction fees, the per-transaction `bad-txns-fee-outofrange`
check, and the accumulated-fee rule. -/
def feeVerdicts (value₁ value₂ : Nat) (spendBoth : Bool) :
    Option (List Nat × Bool × Bool) := do
  let block ← block170
  let coinbase ← coinbasePaying 0
  let spend₁ ← opTrueSpend fundingOutPoint 0
  let spend₂ ← opTrueSpend fundingOutPoint₂ 0
  let candidate ← withTxs block
    (if spendBoth then [coinbase, spend₁, spend₂] else [coinbase, spend₁])
  let utxos := feeUtxos value₁ value₂
  let spentCoins ← utxos.blockSpentCoinsCore? 170 candidate.txs.val
  let fees := List.zipWith loopFee spentCoins candidate.txs.val
  pure (fees, fees.all (· ≤ maxMoney), blockFeesRule.check (spentCoins, candidate.txs.val))

-- A single fee of `maxMoney + 1` fails the per-transaction check and the
-- accumulated check.
#guard feeVerdicts (maxMoney + 1) 0 false == some ([0, maxMoney + 1], false, false)
#guard feeVerdicts maxMoney 0 false == some ([0, maxMoney], true, true)

-- Two fees within `maxMoney` whose sum exceeds it: each transaction passes
-- the per-transaction check, the block fails the accumulated check.
#guard feeVerdicts 1_100_000_000_000_000 1_100_000_000_000_000 true
  == some ([0, 1_100_000_000_000_000, 1_100_000_000_000_000], true, false)
#guard feeVerdicts 1_000_000_000_000_000 1_100_000_000_000_000 true
  == some ([0, 1_000_000_000_000_000, 1_100_000_000_000_000], true, true)

-- Core's running check agrees with the rule on these fee lists.
#guard runningFeesInRange 0 [0, 1_100_000_000_000_000, 1_100_000_000_000_000] == false
#guard runningFeesInRange 0 [0, 1_000_000_000_000_000, 1_100_000_000_000_000] == true

end Tests.BlockReward
