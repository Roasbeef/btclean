import Tests.BlockScriptsFixture
import BtcLean.Consensus.BlockReward

/-!
  # Block fees and the coinbase amount on mainnet block 769436

  The fee and coinbase amount rules of `Consensus/BlockReward.lean` on
  block 769436, over the coin lists of Core's running view
  (`UtxoSet.blockSpentCoinsCore?`) from the set
  `Tests/BlockScriptsFixture.lean` builds from the same cached fixtures (the
  block and the transactions it spends from).

  What this block can exercise. Each coin is bound to the block's outpoint
  by the txid of the spent-from transaction, so the coin values, and with
  them every transaction's fee and the block's fee sum, are the real ones
  up to double-SHA-256 collisions. The block passing both rules at height
  769436, where the subsidy is 6.25 BTC, is evidence that the fee sum and
  the coinbase amount are computed as Core computes them.

  What it cannot exercise. The coins' provenance is unknown (height 0), so
  the coinbase maturity premise says nothing here; nothing checks that the
  coins were unspent before the block, so neither
  `bad-txns-inputs-missingorspent` nor BIP30 is exercised against the real
  chain state; the height is not authenticated beyond the coinbase's BIP34
  push.

  Cases:
  * the block passes both rules at height 769436, and the coinbase's output
    value is at most the fee sum plus 625,000,000 satoshis;
  * the same block fails `bad-cb-amount` at height 840000, after the next
    halving, if its coinbase claims more than the fees plus 3.125 BTC;
  * raising one coin's amount by one satoshi raises the fee sum by one.
-/

namespace Tests.BlockRewardFixture

open BtcLean BtcLean.Consensus Tests.GoldenVectors Tests.BlockFixtures
open Tests.BlockScriptsFixture

/-- Fetch (or reuse) block 769436 and the transactions it spends from, build
the set, and run the checks the module header lists. Returns `true` when
every one holds. -/
def check : IO Bool := do
  let path ← fetchFixture blockHash
  let bytes ← IO.FS.readBinFile path
  let authentic := blockFixtureChecksOut blockHash bytes fun b =>
    decide b.MerkleChecked && decide b.witnessCommits
  let some (block, _) := Serialize.Codec.decode (α := Block) (byteArrayToList bytes)
    | IO.eprintln s!"block {blockHash}: does not decode"; return false
  unless authentic && coinbaseCommitsHeight block blockHeight do
    IO.eprintln s!"block {blockHash}: not authenticated, or its coinbase does not push \
      height {blockHeight}"
    return false
  let own := block.txs.val.map Tx.txid
  let spentFromIds := ((blockSpends block).map (·.txid)).dedup.filter (!own.contains ·)
  let txids := spentFromIds.map displayHex
  fetchTxs txids
  let spentFrom ← txids.mapM loadTx
  let utxos ← match utxosOf own block (spentFromIds.zip spentFrom) with
    | .ok utxos => pure utxos
    | .error e => IO.eprintln s!"block {blockHash}: {e}"; return false
  let some spentCoins := utxos.blockSpentCoinsCore? blockHeight block.txs.val
    | IO.eprintln s!"block {blockHash}: a coin is missing from the set"; return false
  let fees := blockFees spentCoins block.txs.val
  let claimed := coinbaseValueOut block
  let subsidy := blockSubsidy ChainParams.mainnet.subsidyHalvingInterval blockHeight
  let feesOk := blockFeesRule.check (spentCoins, block.txs.val)
  let amountOk := (coinbaseAmountRule ChainParams.mainnet blockHeight).check (spentCoins, block)
  IO.println s!"block {blockHash} at height {blockHeight}: fees {fees}, coinbase claims \
    {claimed}, subsidy {subsidy}; accumulated-fee rule \
    {if feesOk then "passes" else "FAILS"}, coinbase amount rule \
    {if amountOk then "passes" else "FAILS"}"
  -- After the next halving the claim passes only if it is within the fees
  -- plus 3.125 BTC.
  let laterOk := (utxos.blockSpentCoinsCore? 840000 block.txs.val).any fun coins =>
    (coinbaseAmountRule ChainParams.mainnet 840000).check (coins, block)
  let laterExpected := decide (claimed ≤ fees + 312_500_000)
  IO.println s!"  at height 840000 the coinbase amount rule \
    {if laterOk then "passes" else "fails"} (expected \
    {if laterExpected then "passes" else "fails"})"
  -- One satoshi more on one coin is one satoshi more in fees.
  let bumped := ((blockSpends block).find? fun o => (utxos.lookup o).isSome).map fun o =>
    mutateCoin utxos o bumpAmount
  let bumpOk := match bumped.bind (·.blockSpentCoinsCore? blockHeight block.txs.val) with
    | some coins => blockFees coins block.txs.val == fees + 1
    | none => false
  IO.println s!"  one coin's amount + 1: fee sum \
    {if bumpOk then "rises by one" else "DOES NOT rise by one"}"
  return feesOk && amountOk && decide (claimed ≤ fees + subsidy) && laterOk == laterExpected
    && bumpOk

end Tests.BlockRewardFixture
