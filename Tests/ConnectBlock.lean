import Tests.HeaderChain
import BtcLean.Consensus.ValidChain
/-!
  # Connecting blocks on a synthetic chain

  `connectBlockVerdict` on a synthetic chain whose parameters activate every
  rule from the first blocks: the proof of work of `Tests/HeaderChain.lean`'s
  test parameters (limit `2 ^ 256 - 1`, no retargeting), so every header
  with nonce 0 meets its target; BIP34 from height 2; DERSIG,
  CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY and SegWit from height 1, so the
  version rule asks for version 4 and BIP68 and the median-time-past lock
  time cutoff are on; a halving interval of 150.

  The chain is the genesis block, then 101 blocks whose coinbases pay 50 BTC
  to `OP_TRUE`, then a block whose second transaction spends block 1's
  coinbase output, now 101 blocks deep. Each case below mutates that last
  block, or the state it is connected onto, so that exactly one rule group
  fails, and checks that `connectBlockVerdict` names that group: the header
  rule, the stateless rule, BIP34, absolute lock time, BIP30, the input
  checks, the accumulated fee, BIP68, the signature-operation cost, the
  scripts, and the coinbase amount. The mainnet rules that the early mainnet
  blocks of `Tests/MainnetFold.lean` do not reach are all exercised here.

  The header cases include a time below the median time past. The mutated
  header still meets the easy proof-of-work target, which the test checks,
  so that case isolates the median-time-past rule, which the mainnet fold
  cannot.

  The cases with a fabricated state (the fee, signature-operation and script
  cases, and the last section) insert coins directly into the coin set; they
  test the rule, not the reachability of the state. The last section
  connects a block in which an `OP_RETURN` output recreates an unspent
  outpoint where BIP30 is skipped, and a later transaction spends that
  outpoint: Core keeps the old coin, and so does `BlockConnects`.
-/

namespace Tests.ConnectBlock

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow Impl.BitcoinCore
open Tests.HeaderChain

set_option linter.hashCommand false

/-! ## Builders -/

/-- A script with the given bytes. -/
def script (bytes : List UInt8) : Script :=
  if h : bytes.length < 2 ^ 64 then ⟨⟨bytes, h⟩⟩ else ⟨⟨[], by simp⟩⟩

/-- An output paying `value` to the script with the given bytes. -/
def out (value : UInt64) (bytes : List UInt8) : TxOut := ⟨value, script bytes⟩

/-- An input spending `prevout` with the given scriptSig bytes and
sequence. -/
def input (prevout : OutPoint) (scriptSig : List UInt8) (sequence : UInt32 := 0xffffffff) :
    TxIn :=
  ⟨prevout, script scriptSig, sequence⟩

/-- A legacy transaction; an empty input list gives the genesis coinbase
instead, which no case uses. -/
def tx (version : UInt32) (inputs : List TxIn) (outputs : List TxOut) (lockTime : UInt32 := 0) :
    Tx :=
  if h : inputs ≠ [] ∧ inputs.length < 2 ^ 64 ∧ outputs.length < 2 ^ 64 then
    .legacy ⟨version, ⟨inputs, h.2.1⟩, ⟨outputs, h.2.2⟩, lockTime⟩ h.1
  else
    .legacy ChainParams.genesisCoinbaseBody (by simp [ChainParams.genesisCoinbaseBody])

/-- `OP_TRUE`. -/
def opTrue : List UInt8 := [0x51]

/-- The coinbase at `height`: its scriptSig is the BIP34 push of `prefixHeight`
(the height itself unless a case changes it) and one more byte, and it pays
`value` to `OP_TRUE`. -/
def coinbaseAt (height : Nat) (value : UInt64 := 5_000_000_000)
    (prefixHeight : Nat := height) : Tx :=
  tx 1 [input OutPoint.null (coinbaseHeightPrefix prefixHeight ++ [0x00])] [out value opTrue]

/-- A block of version 4 on top of `parent` at `height`, with time
`1000 + 600 * height`, the test bits, nonce 0, and the merkle root of its
transactions. -/
def blockOn (parent : BlockHeader) (height : Nat) (txs : List Tx) : Block :=
  if h : txs.length < 2 ^ 64 then
    { header := ⟨4, parent.hash, (computeMerkleRoot (txs.map Tx.txid)).1,
        UInt32.ofNat (1000 + 600 * height), easyBits, 0⟩
      txs := ⟨txs, h⟩ }
  else ChainParams.mainnetGenesis

/-- The test genesis block: the test genesis header and one coinbase. -/
def genesisBlock : Block :=
  { ChainParams.mainnetGenesis with header := easyGenesis }

/-- The test chain parameters. -/
def testParams : ChainParams where
  genesis := genesisBlock
  subsidyHalvingInterval := 150
  bip34Height := 2
  bip34Hash := 0
  bip30Repeats := []
  bip34ImpliesBip30Limit := 1_000_000
  scriptFlags :=
    { derSigHeight := 1, checkLockTimeVerifyHeight := 1, checkSequenceVerifyHeight := 1,
      segwitHeight := 1, exceptions := [] }

/-- The test proof-of-work parameters. -/
def testPow : PowParams := easyPow

/-- The coinbase-only blocks at heights `height` to `height + count - 1`, on
top of `parent`, oldest first. -/
def coinbaseBlocks : (parent : BlockHeader) → (height count : Nat) → List Block
  | _, _, 0 => []
  | parent, height, count + 1 =>
    let b := blockOn parent height [coinbaseAt height]
    b :: coinbaseBlocks b.header (height + 1) count

/-- Blocks 1 to 101. -/
def early : List Block := coinbaseBlocks easyGenesis 1 101

/-- The state after blocks 1 to 101: the next block has height 102. -/
def state : ChainState := (ChainState.genesis testParams).successors early

/-- The tip header of `state`. -/
def tip : BlockHeader := state.headers.headD easyGenesis

/-- Block 1's coinbase output. -/
def coin1 : OutPoint := ⟨(coinbaseAt 1).txid, 0⟩

/-- Block 101's coinbase output, one block deep at height 102. -/
def coin101 : OutPoint := ⟨(coinbaseAt 101).txid, 0⟩

/-- The spend of block 1's coinbase output: 49 BTC to `OP_TRUE`, a fee of
1 BTC. -/
def spend : Tx := tx 2 [input coin1 []] [out 4_900_000_000 opTrue]

/-- Block 102: a coinbase claiming the subsidy and the fee, and the spend. -/
def good : Block := blockOn tip 102 [coinbaseAt 102 5_100_000_000, spend]

/-- The verdict on block `b` connected onto `s`: the rule name, or `ok`. -/
def verdict (b : Block) (s : ChainState := state) : String :=
  match connectBlockVerdict testPow testParams s b with
  | .ok _ => "ok"
  | .error name => name

/-- The state with a coin inserted at `o`, not a coinbase, at height 0. -/
def withCoin (s : ChainState) (o : OutPoint) (value : UInt64) (bytes : List UInt8) :
    ChainState :=
  { s with utxos := s.utxos.insert o ⟨out value bytes, ⟨0, false⟩⟩ }

/-! ## The chain connects -/

-- Blocks 1 to 101 connect from the genesis state, and the fold ends at
-- `state`.
#guard match connectBlocks testPow testParams (ChainState.genesis testParams) early with
  | some s => s.headers == state.headers && decide (s.utxos = state.utxos)
  | none => false
#guard state.height == 102
-- The genesis block's coinbase output is not in the coin set: a block 1
-- spending it fails the input checks.
#guard verdict (s := ChainState.genesis testParams)
    (blockOn easyGenesis 1 [coinbaseAt 1,
      tx 1 [input ⟨genesisBlock.txs.val.headD (coinbaseAt 0) |>.txid, 0⟩ []] [out 1 opTrue]]) ==
  "inputs"
-- Block 102 connects.
#guard verdict good == "ok"
-- The whole chain is a valid block chain, its headers form a valid header
-- chain, and it is preferred over its prefix and over an invalid longer
-- candidate.
#guard checkValidChain testPow testParams (genesisBlock :: early ++ [good])
#guard (headerParams testPow testParams).checkHeaderChain
  (blockChainHeaders (genesisBlock :: early ++ [good]))
#guard !checkValidChain testPow testParams
  (genesisBlock :: early ++ [{ good with header := { good.header with prevBlockHash := 0 } }])
#guard isPreferredBlockChain testPow testParams
  [genesisBlock :: early, genesisBlock :: early ++ [good],
    genesisBlock :: early ++ [good, blockOn good.header 103 [coinbaseAt 103 6_000_000_000]]]
  (genesisBlock :: early ++ [good])
#guard !isPreferredBlockChain testPow testParams
  [genesisBlock :: early, genesisBlock :: early ++ [good]] (genesisBlock :: early)

/-! ## One failing rule group per case -/

-- Header: the previous-block hash is not the tip's.
#guard verdict { good with header := { good.header with prevBlockHash := 0 } } == "header"
-- Header: the time is below the median time past. Only the time changes, and
-- the changed header's hash still meets the easy proof-of-work target (the
-- second guard), so the median-time-past rule is the part of the header rule
-- that fails.
#guard verdict { good with header := { good.header with time := 0 } } == "header"
#guard testPow.proofOfWorkRule.check
  { good.header with time := 0 }
-- Header: version 3, below what BIP65 requires.
#guard verdict { good with header := { good.header with version := 3 } } == "header"
-- Stateless: the merkle root is not the transactions'.
#guard verdict { good with header := { good.header with merkleRoot := 0 } } == "stateless"
-- Stateless: no coinbase first.
#guard verdict (blockOn tip 102 [spend]) == "stateless"
-- BIP34: the coinbase commits to height 103.
#guard verdict (blockOn tip 102 [coinbaseAt 102 5_100_000_000 103, spend]) == "bad-cb-height"
-- Absolute lock time: a height lock at 200 with a non-final sequence.
#guard verdict (blockOn tip 102 [coinbaseAt 102,
    tx 2 [input coin1 [] 0xfffffffe] [out 4_900_000_000 opTrue] 200]) == "bad-txns-nonfinal"
-- BIP30: on top of block 102, a block repeating the spend, whose output is
-- unspent.
#guard verdict (s := state.successor good)
    (blockOn good.header 103 [coinbaseAt 103, spend]) == "bad-txns-BIP30"
-- Inputs: spending block 101's coinbase output, one block deep.
#guard verdict (blockOn tip 102 [coinbaseAt 102, tx 2 [input coin101 []] [out 1 opTrue]]) ==
  "inputs"
-- Inputs: spending an outpoint that is not in the set.
#guard verdict (blockOn tip 102 [coinbaseAt 102, tx 2 [input ⟨7, 0⟩ []] [out 1 opTrue]]) ==
  "inputs"
-- Inputs: the outputs exceed the input.
#guard verdict (blockOn tip 102 [coinbaseAt 102, tx 2 [input coin1 []] [out 5_000_000_001 opTrue]])
  == "inputs"
-- Accumulated fee: two transactions each paying a fee of 20,000,000 BTC,
-- each within range, their sum above 21,000,000 BTC.
#guard verdict (s := withCoin (withCoin state ⟨7, 0⟩ 2_000_000_000_000_000 opTrue) ⟨8, 0⟩
      2_000_000_000_000_000 opTrue)
    (blockOn tip 102 [coinbaseAt 102, tx 2 [input ⟨7, 0⟩ []] [out 0 opTrue],
      tx 2 [input ⟨8, 0⟩ []] [out 0 opTrue]]) == "bad-txns-accumulated-fee-outofrange"
-- BIP68: a relative height lock of 200 blocks on a coin at height 1.
#guard verdict (blockOn tip 102 [coinbaseAt 102,
    tx 2 [input coin1 [] 200] [out 4_900_000_000 opTrue]]) == "bad-txns-nonfinal (BIP68)"
-- BIP68 passes when the lock has elapsed: 100 blocks on a coin at height 1.
#guard verdict (blockOn tip 102 [coinbaseAt 102 5_100_000_000,
    tx 2 [input coin1 [] 100] [out 4_900_000_000 opTrue]]) == "ok"
-- Signature-operation cost: two outputs of 9,990 `OP_CHECKSIG` each (legacy
-- count 19,980, within the `CheckBlock` limit) and a pay-to-script-hash
-- spend whose redeem script has 100 `OP_CHECKSIG`: cost 80,320.
#guard verdict (s := withCoin state ⟨9, 0⟩ 100_000_000
      ([0xa9, 0x14] ++ List.replicate 20 0 ++ [0x87]))
    (blockOn tip 102 [coinbaseAt 102,
      tx 2 [input ⟨9, 0⟩ ([0x4c, 100] ++ List.replicate 100 0xac)]
        [out 0 (List.replicate 9990 0xac), out 0 (List.replicate 9990 0xac)]]) ==
  "bad-blk-sigops"
-- Scripts: spending a coin locked by `OP_0`.
#guard verdict (s := withCoin state ⟨10, 0⟩ 100_000_000 [0x00])
    (blockOn tip 102 [coinbaseAt 102, tx 2 [input ⟨10, 0⟩ []] [out 0 opTrue]]) == "scripts"
-- Scripts: spending an `OP_RETURN` coin; Core's set would not hold it.
#guard verdict (s := withCoin state ⟨11, 0⟩ 100_000_000 [0x6a])
    (blockOn tip 102 [coinbaseAt 102, tx 2 [input ⟨11, 0⟩ []] [out 0 opTrue]]) == "scripts"
-- Coinbase amount: one satoshi above the subsidy plus the fee.
#guard verdict (blockOn tip 102 [coinbaseAt 102 5_100_000_001, spend]) == "bad-cb-amount"

/-! ## Core's coin set -/

-- An `OP_RETURN` output created by a connected block never enters the coin
-- set.
#guard
  let b := blockOn tip 102 [tx 1 [input OutPoint.null (coinbaseHeightPrefix 102 ++ [0x00])]
    [out 5_000_000_000 opTrue, out 0 [0x6a, 0x01, 0x02]]]
  match connectBlock testPow testParams state b with
  | some next =>
    next.utxos.lookup ⟨(b.txs.val.headD spend).txid, 1⟩ == none
      && (next.utxos.lookup ⟨(b.txs.val.headD spend).txid, 0⟩).isSome
  | none => false

/-! ## An unspendable output recreating an unspent outpoint -/

/-- The test parameters with BIP30 skipped below height 1,000,000 on this
chain: `BIP34Hash` is the hash of this chain's block 2. -/
def skipParams : ChainParams :=
  { testParams with
    bip34Hash :=
      ((ancestorHeaders state.headers.length state.headers 2).head?.map BlockHeader.hash).getD 0 }

/-- A spend of block 1's coinbase output whose first output is `OP_RETURN`. -/
def recreated : Tx := tx 2 [input coin1 []] [out 0 [0x6a], out 4_900_000_000 opTrue]

/-- The outpoint of `recreated`'s `OP_RETURN` output. -/
def staleCoin : OutPoint := ⟨recreated.txid, 0⟩

/-- A state whose set already holds a spendable coin at `staleCoin`, as if an
earlier transaction with `recreated`'s txid had created it. -/
def staleState : ChainState := withCoin state staleCoin 100_000_000 opTrue

/-- Block 102: the coinbase, `recreated`, then a spend of `staleCoin`. -/
def recreateBlock : Block :=
  blockOn tip 102 [coinbaseAt 102 5_100_000_000, recreated,
    tx 2 [input staleCoin []] [out 100_000_000 opTrue]]

-- BIP30 is skipped for this block under `skipParams` and enforced under
-- `testParams`.
#guard !decide (skipParams.Bip30Enforced staleState.headers recreateBlock.header)
#guard verdict (s := staleState) recreateBlock == "bad-txns-BIP30"
-- Core's `AddCoin` drops the `OP_RETURN` output before its overwrite test and
-- keeps the old coin, so the later spend reads the spendable coin and the
-- block connects, as it does in Core.
#guard match connectBlockVerdict testPow skipParams staleState recreateBlock with
  | .ok next => next.utxos.lookup staleCoin == none
  | .error _ => false
-- The tree's running set replaces the coin with the `OP_RETURN` output, so
-- the script rule on the tree's coin lists rejects the same block.
#guard !((staleState.utxos.blockSpentCoins? 102 recreateBlock.txs.val).any fun spentCoins =>
  (Script.connectBlockScriptsRule skipParams.scriptFlags 102).check (spentCoins, recreateBlock))

end Tests.ConnectBlock
