import BtcLean.Script.Spend.Block
import BtcLean.Consensus.BlockCoreView
import Tests.GoldenVectors
import Tests.ScriptSpend.Harness

/-!
  # The script rule of a block on mainnet block 170

  `connectBlockScriptsRule ScriptFlagParams.mainnet 170` on block 170
  (2009-01-12), the block of the first Bitcoin payment, with the coins its
  transactions spend. Both inputs are already in the tree
  (`Tests/GoldenVectors.lean`): the block's raw bytes and the block-9
  coinbase whose only output the payment spends. Nothing is fetched.

  Block 170 has two transactions: its coinbase, and the payment, whose one
  input spends a P2PK output with an ECDSA signature. At height 170 the
  block's flags are P2SH, WITNESS and TAPROOT, so the payment's input runs
  through `verifyScript` with a real signature check.

  Cases:
  * the block with the coin the payment really spends passes;
  * the block with the payment paired with a different P2PK coin (block
    170's own coinbase output) fails its script check;
  * a coin list of the wrong length for the payment fails without running a
    script, and so does a list with no coin list for the payment;
  * the coinbase is skipped: its coin list is empty, under which
    `scriptCheck` rejects it, and the block still passes; giving it a coin
    list makes no difference.

  The same block also runs over the coin lists of Core's running view,
  `UtxoSet.blockSpentCoinsCore?`, computed from a UTXO set, as
  `BlockConnects` reads them:
  * a set holding only the coin the payment spends gives the coin lists
    `[[], [coin]]`, and the block passes;
  * the empty set gives no coin lists, and the block fails.

  `connectBlockScriptsVerdict` is the rule on those coin lists, `false` when
  they do not exist.

  A hand-built block checks a spend inside a block. It has block 170's
  header and coinbase, then a transaction spending a coin from the set,
  then a transaction spending that transaction's output. Every scriptPubKey
  is `OP_TRUE` and every scriptSig is empty, so no signature is involved:
  * in that order the block passes, and the third transaction's coin list
    is the second transaction's output, stamped with the block's height;
  * with the two spends swapped the block fails, since the output is not in
    the set when the spend of it is looked up;
  * with the set empty the block fails.
-/

namespace Tests.BlockScripts

open BtcLean BtcLean.Consensus BtcLean.Script Tests.GoldenVectors Tests.ScriptSpend

set_option linter.hashCommand false

/-- Block 170, decoded from its raw bytes. -/
def block170 : Option Block := do
  let bytes ← hexBytes? block170Hex
  let (block, _) ← Serialize.Codec.decode (α := Block) bytes
  pure block

/-- The coin the payment of block 170 spends: output 0 of the block-9
coinbase. -/
def paymentCoin : Option Coin := do
  let coinbase ← hexBytes? block9CoinbaseHex >>= decodeTxExact
  (coinbase.body.outputs.val[0]?).map coinOf

/-- A P2PK coin under a different key: output 0 of block 170's own
coinbase. -/
def otherCoin : Option Coin := do
  let block ← block170
  let coinbase ← block.txs.val[0]?
  (coinbase.body.outputs.val[0]?).map coinOf

/-- The mainnet rule's verdict on block 170 at height 170, with the coin
lists built from the payment's real coin and the other coin. -/
def block170Verdict (spentCoins : Coin → Coin → List (List Coin)) : Option Bool := do
  let block ← block170
  let paid ← paymentCoin
  let other ← otherCoin
  pure ((connectBlockScriptsRule ScriptFlagParams.mainnet 170).check
    (spentCoins paid other, block))

-- Block 170's hash is neither exception hash, and its flags are P2SH,
-- WITNESS and TAPROOT.
#guard block170.map (fun block =>
  (block.header.hash != ScriptFlagParams.bip16ExceptionHash,
    block.header.hash != ScriptFlagParams.taprootExceptionHash,
    ScriptFlagParams.mainnet.blockScriptFlags 170 block.header.hash ==
      ScriptFlagParams.defaultFlags)) == some (true, true, true)

-- The block with the coin the payment really spends passes.
#guard block170Verdict (fun paid _ => [[], [paid]]) == some true

-- The payment paired with a coin under a different key fails its signature
-- check, and the block fails.
#guard block170Verdict (fun _ other => [[], [other]]) == some false

-- A coin list of the wrong length for the payment fails, and so does a list
-- with no coin list for the payment.
#guard block170Verdict (fun _ _ => [[], []]) == some false
#guard block170Verdict (fun paid _ => [[], [paid, paid]]) == some false
#guard block170Verdict (fun _ _ => [[]]) == some false

-- The coinbase is skipped. Under its empty coin list `scriptCheck` rejects
-- its input, yet the block passes; a coin list for it changes nothing.
#guard block170.map (fun block =>
  (block.txs.val.map fun tx => decide tx.Coinbase,
    block.txs.val[0]?.map fun coinbase =>
      scriptCheck (ScriptFlagParams.mainnet.blockScriptFlags 170 block.header.hash) [] 0
        coinbase)) == some ([true, false], some false)
#guard block170Verdict (fun paid _ => [[paid], [paid]]) == some true

/-! ## Coin lists computed from a UTXO set -/

/-- The block-9 coinbase, whose output 0 the payment of block 170 spends. -/
def block9Coinbase : Option Tx := hexBytes? block9CoinbaseHex >>= decodeTxExact

/-- The set holding only the coin the payment of block 170 spends: output 0
of the block-9 coinbase, created at height 9 in coinbase position. -/
def block170Utxos : Option UtxoSet := do
  let coinbase ← block9Coinbase
  let output ← coinbase.body.outputs.val[0]?
  pure ((∅ : UtxoSet).insert ⟨coinbase.txid, 0⟩ ⟨output, ⟨9, true⟩⟩)

/-- The mainnet script rule at `height` on the coin lists of Core's running
view from `utxos`, or `false` when those lists do not exist. -/
def connectBlockScriptsVerdict (height : Nat) (utxos : UtxoSet) (block : Block) : Bool :=
  (utxos.blockSpentCoinsCore? height block.txs.val).any fun spentCoins =>
    (connectBlockScriptsRule ScriptFlagParams.mainnet height).check (spentCoins, block)

/-- The mainnet script rule on block 170 at height 170 from a UTXO set. -/
def block170UtxoVerdict (utxos : UtxoSet) : Option Bool :=
  block170.map (connectBlockScriptsVerdict 170 utxos)

-- From the set holding the one coin, the coin lists are `[[], [coin]]` and
-- the block passes.
#guard (do
  let utxos ← block170Utxos
  let block ← block170
  let coinbase ← block9Coinbase
  let output ← coinbase.body.outputs.val[0]?
  pure (utxos.blockSpentCoinsCore? 170 block.txs.val == some [[], [⟨output, ⟨9, true⟩⟩]]))
  == some true
#guard (block170Utxos.bind block170UtxoVerdict) == some true

-- From the empty set there are no coin lists, and the block fails.
#guard block170.map (fun block => (∅ : UtxoSet).blockSpentCoinsCore? 170 block.txs.val)
  == some none
#guard block170UtxoVerdict ∅ == some false

/-! ## A spend inside a block -/

/-- The scriptPubKey `OP_TRUE`, which an empty scriptSig satisfies. -/
def opTrue : List UInt8 := [0x51]

/-- The outpoint of the coin the hand-built block spends first. Its txid is
made up; only the set has to hold it. -/
def fundingOutPoint : OutPoint := ⟨⟨List.replicate 32 0x11, by simp⟩, 0⟩

/-- The set holding one `OP_TRUE` coin of 50,000 satoshis at
`fundingOutPoint`. -/
def fundingUtxos : UtxoSet :=
  (∅ : UtxoSet).insert fundingOutPoint ⟨⟨50000, ⟨opTrue, by decide⟩⟩, ⟨100, false⟩⟩

/-- A transaction with one input spending `outpoint` with an empty
scriptSig, and one `OP_TRUE` output of `value` satoshis. -/
def opTrueSpend (outpoint : OutPoint) (value : Nat) : Option Tx :=
  decodeTxExact (serializeTx 1 [(Serialize.Codec.encode outpoint, [], 0xffffffff)]
    (le 8 value ++ prefixed opTrue) 1 [[]] 0)

/-- The hand-built block's header and coinbase (block 170's), the
transaction spending `fundingOutPoint`, and the transaction spending that
transaction's output. -/
def inBlockParts : Option (Block × Tx × Tx × Tx) := do
  let block ← block170
  let coinbase ← block.txs.val[0]?
  let parent ← opTrueSpend fundingOutPoint 40000
  let child ← opTrueSpend ⟨parent.txid, 0⟩ 30000
  pure (block, coinbase, parent, child)

/-- The block with its transactions replaced by `txs`. -/
def withTxs (block : Block) (txs : List Tx) : Option Block :=
  (Serialize.CountedList.ofList? txs).map fun counted => { block with txs := counted }

/-- The mainnet script rule at height 170 on the hand-built block from a UTXO
set, with its transactions in the order `order` picks. -/
def inBlockVerdict (utxos : UtxoSet) (order : Tx → Tx → Tx → List Tx) : Option Bool := do
  let (block, coinbase, parent, child) ← inBlockParts
  let candidate ← withTxs block (order coinbase parent child)
  pure (connectBlockScriptsVerdict 170 utxos candidate)

-- In order, the block passes, and the child's coin is the parent's output
-- stamped with height 170 and no coinbase flag.
#guard inBlockVerdict fundingUtxos (fun cb parent child => [cb, parent, child]) == some true
#guard (do
  let (_, coinbase, parent, child) ← inBlockParts
  let output ← parent.body.outputs.val[0]?
  let funding ← fundingUtxos.lookup fundingOutPoint
  pure (fundingUtxos.blockSpentCoinsCore? 170 [coinbase, parent, child]
    == some [[], [funding], [⟨output, ⟨170, false⟩⟩]])) == some true

-- With the two spends swapped, the child's input is missing when it is
-- looked up, and the block fails.
#guard inBlockVerdict fundingUtxos (fun cb parent child => [cb, child, parent]) == some false

-- From the empty set the block fails.
#guard inBlockVerdict ∅ (fun cb parent child => [cb, parent, child]) == some false

end Tests.BlockScripts
