import Tests.SoftForkBlocks
import Tests.TransactionFixtures
import BtcLean.Consensus.PreBip34CoinbaseRepeats
/-!
  # The mainnet coinbases behind the pre-BIP34 data facts

  `Consensus/PreBip34CoinbaseRepeats.lean` reduces
  `PreBip34CoinbaseRepeatsUnspent` to four statements about the chain's
  coinbases. This test checks, on the real mainnet blocks, the parts that a
  handful of blocks can show.

  * The listed repeats (`mainnetPreBip34Repeats`) are repeats: the coinbase
    of block 91,880 has the txid of block 91,722's, and that of 91,842 the
    txid of 91,812's.
  * At the listed indication (`mainnetPreBip34Indications`), block
    176,684's first scriptSig begins with the push of 490,897, and block
    490,897's coinbase has a different txid: `IndicatedCoinbasesDiffer` at
    its one mainnet pair. Block 490,897's own first scriptSig begins with
    the push of 490,897, as BIP34 requires.
  * The lowest indicated height, 209,921, is below the BIP34 height: block
    209,920's first scriptSig begins with the push of 209,921, and block
    209,921 (whose parent is 209,920) has a coinbase with a different txid.
    That is one instance of `PreBip34RepeatPairs`, a repeat that did not
    happen wholly below the BIP34 height.

  * Every output of the coinbases of 91,722 and 91,812 has a spendable
    scriptPubKey. `RepeatPairsUnspent`, `PreBip34CoinbaseRepeatsUnspent`
    and `CoinbaseNewOrOverwrites` quantify over the outputs with a
    spendable scriptPubKey only, so at the two mainnet pairs the
    restriction exempts no output.

  Build-time `#guard`s below show why the restriction is there, on a
  hand-built coinbase whose only output is `OP_RETURN`: Core's fold from
  the empty set does not add its outpoint, so a repeat of it passes the
  BIP30 condition; the spendable-only condition holds for the repeat, and a
  condition asking for every created outpoint in the set fails.

  It does not check the rest of `PreBip34RepeatPairs` or
  `PreBip34Indications`, which need every coinbase below 227,931, nor
  `RepeatPairsUnspent` at 91,722/91,880, which needs the coin set at
  91,880 or the blocks between.

  Each block is fetched by its display hash (the helpers of
  `Tests/SoftForkBlocks.lean`) and must decode, re-encode byte for byte,
  hash to that hash and satisfy its merkle commitment. Heights below the
  BIP34 height are not committed by the blocks; their hashes are pinned
  from mempool.space and blockstream.info, and at 91,842 and 91,880 they
  are `ChainParams.mainnet`'s BIP30 list. Block 490,897's height is
  committed by its BIP34 push.
-/

namespace Tests.PreBip34Coinbases

open BtcLean BtcLean.Consensus
open Tests.SoftForkBlocks (loadBlock)
open Tests.BlockScriptsFixture (displayHex)

set_option linter.hashCommand false

/-- The txid of a block's first transaction, if it has one. -/
def coinbaseTxid? (b : Block) : Option Hash256 :=
  b.txs.val.head?.map Tx.txid

/-- Whether the block's first scriptSig begins with the push of `height`. -/
def indicates (b : Block) (height : Nat) : Bool :=
  (coinbaseHeightPrefix height).isPrefixOf b.firstScriptSig

/-- Whether the block has a first transaction and every output of it has a
spendable scriptPubKey. -/
def coinbaseSpendable (b : Block) : Bool :=
  match b.txs.val.head? with
  | some coinbase => coinbase.body.outputs.val.all fun output => !output.scriptPubKey.isUnspendable
  | none => false

/-! ## Why the repeat hypotheses exempt unspendable outputs -/

/-- A coinbase-shaped transaction whose only output is the unspendable
script `OP_RETURN`. -/
def opReturnCoinbase : Tx :=
  .legacy
    { version := 1
      inputs := ⟨[Tests.TransactionFixtures.coinbaseInput 4], by simp⟩
      outputs := ⟨[{ value := 0, scriptPubKey := ⟨⟨[0x6a], by decide⟩⟩ }], by decide⟩
      lockTime := 0 }
    (by simp)

/-- Core's coin set after `opReturnCoinbase` at height 1, from the empty
set. -/
def afterOpReturnCoinbase : UtxoSet :=
  (∅ : UtxoSet).applyTxsCore 1 [opReturnCoinbase]

-- The output is unspendable, and Core's fold does not add its outpoint.
#guard opReturnCoinbase.body.creates.all fun entry => entry.2.scriptPubKey.isUnspendable
#guard opReturnCoinbase.body.creates.all fun entry =>
  (afterOpReturnCoinbase.lookup entry.1).isNone
-- So a repeat of the coinbase passes the BIP30 condition `CreatesNoUnspent`.
#guard decide (CreatesNoUnspent afterOpReturnCoinbase [opReturnCoinbase])
-- The spendable-only overwrite condition holds for the repeat.
#guard opReturnCoinbase.body.creates.all fun entry =>
  entry.2.scriptPubKey.isUnspendable || (afterOpReturnCoinbase.lookup entry.1).isSome
-- A condition over every created outpoint fails for it.
#guard !opReturnCoinbase.body.creates.all fun entry =>
  (afterOpReturnCoinbase.lookup entry.1).isSome
#guard !opReturnCoinbase.body.creates.isEmpty

/-- Print one named check and return its result. -/
def report (name : String) (ok : Bool) : IO Bool := do
  IO.println s!"  {name}: {if ok then "ok" else "FAILED"}"
  return ok

/-- Run the checks; returns `true` when all pass. -/
def check : IO Bool := do
  try
    let p := ChainParams.mainnet
    let hash91722 := "00000000000271a2dc26e7667f8419f2e15416dc6955e5a6c6cdf3f2574dd08e"
    let hash91812 := "00000000000af0aed4792b1acee3d966af36cf5def14935db8de83d6f9306f2f"
    let hash91842 := displayHex ((p.bip30Repeats.lookup 91842).getD 0)
    let hash91880 := displayHex ((p.bip30Repeats.lookup 91880).getD 0)
    let hash176684 := "000000000000091532c857f95775373505619fa7e6c1212beca0cbd2d7125058"
    let hash490897 := "0000000000000000008083485684de2ea7f381231b32600330d5658da41d8d34"
    let hash209920 := "000000000000024f743ba8fadbeb4310cf6d0a23b4cd403fe59143ba0b4d1f92"
    let hash209921 := "00000000000004149d976260d412487a1dcdc23ca52ae29b77fe56409303aa6e"
    let b91722 ← loadBlock hash91722
    let b91812 ← loadBlock hash91812
    let b91842 ← loadBlock hash91842
    let b91880 ← loadBlock hash91880
    let b176684 ← loadBlock hash176684
    let b490897 ← loadBlock hash490897
    let b209920 ← loadBlock hash209920
    let b209921 ← loadBlock hash209921
    IO.println "pre-BIP34 coinbases:"
    let results ← [
      report "the listed pairs are 91,722/91,880, 91,812/91,842 and 176,684/490,897"
        (mainnetPreBip34Repeats == [(91722, 91880), (91812, 91842)] &&
          mainnetPreBip34Indications == [(176684, 490897)]),
      report "91,880's coinbase has the txid of 91,722's"
        ((coinbaseTxid? b91722).isSome && coinbaseTxid? b91722 == coinbaseTxid? b91880),
      report "91,842's coinbase has the txid of 91,812's"
        ((coinbaseTxid? b91812).isSome && coinbaseTxid? b91812 == coinbaseTxid? b91842),
      report "every output of 91,722's coinbase is spendable" (coinbaseSpendable b91722),
      report "every output of 91,812's coinbase is spendable" (coinbaseSpendable b91812),
      report "176,684 indicates 490,897" (indicates b176684 490897),
      report "490,897 begins with its own height push (BIP34)" (indicates b490897 490897),
      report "490,897's coinbase txid differs from 176,684's"
        ((coinbaseTxid? b490897).isSome && (coinbaseTxid? b176684).isSome &&
          coinbaseTxid? b490897 != coinbaseTxid? b176684),
      report "209,920 indicates 209,921" (indicates b209920 209921),
      report "209,921's parent is 209,920"
        (b209921.header.prevBlockHash == b209920.header.hash),
      report "209,921's coinbase txid differs from 209,920's"
        ((coinbaseTxid? b209921).isSome && (coinbaseTxid? b209920).isSome &&
          coinbaseTxid? b209921 != coinbaseTxid? b209920)].mapM id
    let ok := results.all id
    IO.println s!"pre-BIP34 coinbases: {results.count true} of {results.length} pass"
    return ok
  catch e =>
    IO.eprintln s!"pre-BIP34 coinbases: {e}"
    return false

end Tests.PreBip34Coinbases
