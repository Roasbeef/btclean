import BtcLean.Consensus.BlockSigOpsConnect
import Tests.BlockReward

/-!
  # The signature-operation cost limit at connect time

  `#guard`s for `Consensus/BlockSigOpsConnect.lean`, on block 170 and on
  hand-built blocks with block 170's header at height 170, where the block's
  flags include P2SH.

  The hand-built block has a coinbase with no signature operations and one
  transaction that spends a P2SH coin with a scriptSig pushing a redeem
  script of `n` `OP_CHECKSIG`s, and pays one output whose scriptPubKey is
  `m` `OP_CHECKSIG`s. Its cost is `4 * m` (legacy) plus `4 * n` (P2SH, read
  from the coin).

  Cases:
  * block 170 passes from the set holding the coin its payment spends;
  * with `m = 19,990` and `n = 10` the cost is exactly 80,000 and the block
    passes; with `n = 11` the cost is 80,004 and the block fails
    `bad-blk-sigops`, while the `CheckBlock` legacy count rule passes both;
  * with the coin's scriptPubKey `OP_TRUE` instead of P2SH, the redeem
    script is not counted and the `n = 11` block passes;
  * with fewer coin lists than transactions, the bound
    `BlockSigOpCostWithinLimit` alone drops the unpaired transactions and
    passes a block of cost 80,004, which the connect-time coin-list rule
    rejects;
  * a missing coin leaves Core's running view without coin lists, so the
    rule fails.

  The rule runs on the coin lists of Core's running view,
  `UtxoSet.blockSpentCoinsCore?`, as `BlockConnects` applies it.
-/

namespace Tests.BlockSigOpsConnect

open BtcLean BtcLean.Consensus BtcLean.Script Tests.BlockScripts Tests.BlockReward
open Tests.ScriptSpend

set_option linter.hashCommand false

-- Block 170 passes from the set holding the coin its payment spends.
#guard (do
  let block ← block170
  let utxos ← block170Utxos
  let spentCoins ← utxos.blockSpentCoinsCore? 170 block.txs.val
  pure ((connectBlockSigOpCostRule ScriptFlagParams.mainnet 170).check (spentCoins, block)))
  == some true

/-- A P2SH scriptPubKey (`OP_HASH160 <20 bytes> OP_EQUAL`) with a made-up
hash; the count reads only the template. -/
def p2shScript : List UInt8 := [0xa9, 0x14] ++ List.replicate 20 0x33 ++ [0x87]

/-- The set holding a 50,000-satoshi coin with scriptPubKey `script` at
`fundingOutPoint`. -/
def sigOpUtxos (script : List UInt8) : UtxoSet :=
  match Serialize.CountedList.ofList? script with
  | some code => (∅ : UtxoSet).insert fundingOutPoint ⟨⟨50000, ⟨code⟩⟩, ⟨100, false⟩⟩
  | none => ∅

/-- The transaction spending `fundingOutPoint` with a scriptSig pushing a
redeem script of `n` `OP_CHECKSIG`s (`n < 76`), paying one output whose
scriptPubKey is `m` `OP_CHECKSIG`s. -/
def heavySpend (n m : Nat) : Option Tx :=
  decodeTxExact (serializeTx 1
    [(Serialize.Codec.encode fundingOutPoint, UInt8.ofNat n :: List.replicate n 0xac, 0xffffffff)]
    (le 8 1000 ++ prefixed (List.replicate m 0xac)) 1 [[]] 0)

/-- The hand-built block: block 170's header, a zero-value coinbase, and
`heavySpend n m`. -/
def heavyBlock (n m : Nat) : Option Block := do
  let block ← block170
  let coinbase ← coinbasePaying 0
  let spend ← heavySpend n m
  withTxs block [coinbase, spend]

/-- The cost of `heavyBlock n m` from `sigOpUtxos script`, the connect-time
verdict, and the `CheckBlock` legacy verdict. -/
def heavyVerdict (script : List UInt8) (n m : Nat) : Option (Nat × Bool × Bool) := do
  let block ← heavyBlock n m
  let utxos := sigOpUtxos script
  let spentCoins ← utxos.blockSpentCoinsCore? 170 block.txs.val
  let flags := ScriptFlagParams.mainnet.blockScriptFlags 170 block.header.hash
  pure (blockSigOpCost (coreSigOpCost flags) spentCoins block.txs.val,
    (connectBlockSigOpCostRule ScriptFlagParams.mainnet 170).check (spentCoins, block),
    (legacySigOpCountRule Tx.legacySigOpCount).check block.txs.val)

-- Exactly at the limit the block passes; four over, it fails, although the
-- legacy count alone is within the `CheckBlock` limit.
#guard heavyVerdict p2shScript 10 19990 == some (80000, true, true)
#guard heavyVerdict p2shScript 11 19990 == some (80004, false, true)

-- Spending a coin that is not P2SH, the redeem script is not counted.
#guard heavyVerdict opTrue 11 19990 == some (79960, true, true)

-- The bound alone drops transactions without a coin list; the
-- connect-time coin-list rule rejects the mismatch.
#guard (do
  let block ← heavyBlock 11 19990
  let flags := ScriptFlagParams.mainnet.blockScriptFlags 170 block.header.hash
  pure (decide (BlockSigOpCostWithinLimit (coreSigOpCost flags) [[]] block.txs.val),
    (connectBlockSigOpCostRule ScriptFlagParams.mainnet 170).check ([[]], block)))
  == some (true, false)

-- From the empty set the coin is missing and the rule fails.
#guard (heavyBlock 10 19990).map (fun block =>
  ((∅ : UtxoSet).blockSpentCoinsCore? 170 block.txs.val).any fun spentCoins =>
    (connectBlockSigOpCostRule ScriptFlagParams.mainnet 170).check (spentCoins, block))
  == some false

end Tests.BlockSigOpsConnect
