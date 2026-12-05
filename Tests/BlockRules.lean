import Tests.BlockMerkle
import Tests.TransactionFixtures
/-!
  # The block size, coinbase, transaction and witness rules on built blocks

  Hand-built blocks run against the rules of `Consensus/BlockStateless.lean`,
  `Consensus/BlockWitness.lean` and the composed `Consensus/BlockCheck.lean`.
  Each case names the Core reject string it exercises. No Core JSON vectors
  exist for these block rules, so the cases are built here, and the witness
  part of `validation_tests.cpp` `block_malleation` (`:309-360`) is
  transcribed.

  The inline `#guard`s run at build time. The size boundary cases build
  megabyte blocks and run in the compiled `lake test` driver instead
  (`boundaryChecks`). Everything here is tested on these inputs, not proved.
-/

namespace Tests.BlockRules

open BtcLean BtcLean.Serialize Tests.GoldenVectors Tests.BlockMerkle
  Tests.TransactionFixtures Consensus

set_option linter.hashCommand false

/-! ## Fixtures -/

/-- A null-prevout input with the given scriptSig and the final sequence, as
Core's default `CTxIn` with a scriptSig. -/
def nullInput (script : List UInt8) (h : script.length < 2 ^ 64 := by simp) : TxIn :=
  { prevout := OutPoint.null, scriptSig := ⟨⟨script, h⟩⟩, sequence := 0xffffffff }

/-- A commitment output carrying the given 32 bytes, with Core's default output
value `-1` (all bits set on the wire). -/
def commitmentOutput (commitment : Bytes 32) : TxOut :=
  { value := 0xffffffffffffffff
    scriptPubKey := ⟨⟨commitmentHeader ++ commitment.val, by simp [commitmentHeader]⟩⟩ }

/-- The zero witness reserved value. -/
def zeroReserved : Bytes 32 := ⟨List.replicate 32 0, by simp⟩

/-- A witness-free coinbase with an empty scriptSig and the given outputs, as
`create_coinbase_tx(false)` builds it. -/
def legacyCoinbase (outputs : List TxOut) (h : outputs.length < 2 ^ 64 := by simp) : Tx :=
  .legacy
    { version := 2, inputs := ⟨[nullInput []], by decide⟩, outputs := ⟨outputs, h⟩,
      lockTime := 0 }
    (by simp)

/-- A SegWit coinbase whose input carries the given nonempty witness stack. -/
def segwitCoinbase (stack : List (List UInt8)) (outputs : List TxOut)
    (hstack : stack ≠ [] := by simp) (hitems : ∀ item ∈ stack, item.length < 2 ^ 64 := by simp)
    (hlen : stack.length < 2 ^ 64 := by simp)
    (h : outputs.length < 2 ^ 64 := by simp) : Tx :=
  let witness : WitnessStack :=
    ⟨stack.attach.map fun item => ⟨item.1, hitems item.1 item.2⟩, by simpa using hlen⟩
  let input : SegwitInput := { input := nullInput [], witness := witness }
  .segwit 2 ⟨[input], by simp⟩ ⟨outputs, h⟩ 0
    ⟨input, by simp, by simpa [WitnessStack.NonEmpty, witness, input] using hstack⟩

/-- Core's second transaction of the witness case
(`validation_tests.cpp:312-318`): one default input whose witness stack is the
single item `[byte]`, and no outputs. -/
def witnessSpend (byte : UInt8) : Tx :=
  let input : SegwitInput :=
    { input := nullInput [], witness := ⟨[⟨[byte], by simp⟩], by simp⟩ }
  .segwit 2 ⟨[input], by simp⟩ ⟨[], by simp⟩ 0
    ⟨input, by simp, by simp [WitnessStack.NonEmpty, input]⟩

/-- The commitment a coinbase must carry for the given non-coinbase
transactions and the zero reserved value. -/
def validCommitment (rest : List Tx) : Bytes 32 :=
  witnessCommitment (Merkle.root (0 :: rest.map Tx.wtxid)) zeroReserved

/-- A block whose header merkle root is Core's root over its txids. -/
def blockWith (txs : List Tx) (h : txs.length < 2 ^ 64 := by simp) : Block :=
  blockOf txs (coreRoot txs).1 h

/-- The mainnet SegWit height, from `ScriptFlagParams.mainnet`. -/
def segwitHeight : Nat := ScriptFlagParams.mainnet.segwitHeight

/-- The witness rule at the mainnet SegWit height. -/
def witnessCheck (height : Nat) (b : Block) : Bool :=
  (witnessRule segwitHeight).check (height, b)

#guard segwitHeight == 481824

/-! ## `bad-blk-length`, `bad-cb-missing`, `bad-cb-multiple`, `CheckTransaction` -/

/-- A coinbase with a two-byte scriptSig and one 50-bitcoin output. -/
def goodCoinbase : Tx := coinbaseTx 2

/-- A block of the coinbase and one ordinary transaction. -/
def goodBlock : Block := blockWith [goodCoinbase, legacyExample]

#guard blockLengthRule.check goodBlock
#guard coinbaseFirstRule.check goodBlock
#guard coinbaseUniqueRule.check goodBlock
#guard checkTransactionsRule.check goodBlock
#guard legacySigOpsRule.check goodBlock
#guard checkBlockRule.check goodBlock
#guard blockWeightRule.check goodBlock
#guard merkleRule.check goodBlock
#guard (blockStatelessRule segwitHeight).check (segwitHeight, goodBlock)
#guard (blockStatelessRule segwitHeight).check (0, goodBlock)

-- `bad-blk-length` and `bad-cb-missing`: a block without transactions.
#guard !blockLengthRule.check (blockWith [])
#guard !coinbaseFirstRule.check (blockWith [])
-- `bad-cb-missing`: the first transaction is not a coinbase.
#guard !coinbaseFirstRule.check (blockWith [legacyExample, goodCoinbase])
-- `bad-cb-multiple`: a second coinbase.
#guard coinbaseFirstRule.check (blockWith [goodCoinbase, coinbaseTx 3])
#guard !coinbaseUniqueRule.check (blockWith [goodCoinbase, coinbaseTx 3])
-- `bad-cb-length`, through `CheckTransaction`: a one-byte coinbase scriptSig.
#guard coinbaseFirstRule.check (blockWith [coinbaseTx 1, legacyExample])
#guard !checkTransactionsRule.check (blockWith [coinbaseTx 1, legacyExample])
-- `bad-cb-length` at the upper end: 100 bytes pass, 101 fail.
#guard checkTransactionsRule.check (blockWith [coinbaseTx 100])
#guard !checkTransactionsRule.check (blockWith [coinbaseTx 101])
-- `bad-txns-vin-empty`, through `CheckTransaction`: the empty transaction.
#guard !checkTransactionsRule.check (blockWith [goodCoinbase, emptyTx])
-- `bad-txns-prevout-null`: a non-coinbase transaction with two null inputs.
#guard !checkTransactionsRule.check
  (blockWith [goodCoinbase, legacyTx [nullInput [], nullInput [0]] [ordinaryOutput]])
-- The three checks together are the `CoinbaseWellFormed`-then-`WellFormed` shape.
#guard decide goodCoinbase.CoinbaseWellFormed && decide legacyExample.WellFormed

/-! ## Sizes and weight -/

-- One empty transaction: 80 header bytes, a one-byte count, ten bytes.
#guard (blockWith [coreEmpty 0]).strippedSize == 91
#guard (blockWith [coreEmpty 0]).size == 91
#guard (blockWith [coreEmpty 0]).weight == 364
-- A witness-free block's sizes agree; witness data adds to the total only.
#guard goodBlock.strippedSize == goodBlock.size
#guard (blockWith [goodCoinbase, segwitExample]).strippedSize == goodBlock.strippedSize
#guard (blockWith [goodCoinbase, segwitExample]).size
  == goodBlock.size + (Codec.encode segwitExample).length - (Codec.encode legacyExample).length
-- The stripped size is the `CTransaction` serialization without witness.
#guard (blockWith [goodCoinbase, segwitExample]).encodeStripped
  == Codec.encode (blockWith [goodCoinbase, legacyExample])

/-! ## `GetWitnessCommitmentIndex` -/

#guard (blockWith []).witnessCommitmentIndex == -1
#guard (blockWith [legacyCoinbase [ordinaryOutput]]).witnessCommitmentIndex == -1
#guard (blockWith [legacyCoinbase [commitmentOutput zeroReserved]]).witnessCommitmentIndex == 0
-- The last commitment-shaped output wins.
#guard (blockWith [legacyCoinbase
    [commitmentOutput zeroReserved, commitmentOutput (validCommitment []), ordinaryOutput]]
  ).witnessCommitmentIndex == 1
#guard (blockWith [legacyCoinbase
    [commitmentOutput zeroReserved, commitmentOutput (validCommitment []), ordinaryOutput]]
  ).coreWitnessCommitment? == some (validCommitment [])

/-! ## `block_malleation`, witness part (`validation_tests.cpp:309-360`) -/

/-- The block of `create_coinbase_tx(true)` (zero commitment bytes) and the
witness spend (`:310-319`). -/
def malleated0 : Block :=
  blockWith [segwitCoinbase [zeroReserved.val] [commitmentOutput zeroReserved], witnessSpend 0]

-- With the commitment not expected (`check_witness_root=false`), the witness
-- data is rejected: `unexpected-witness`.
#guard merkleRule.check malleated0
#guard !witnessCheck (segwitHeight - 1) malleated0
-- With the commitment expected, the zero commitment does not match:
-- `bad-witness-merkle-match`. The reserved value is present.
#guard malleated0.witnessReservedValue? == some zeroReserved
#guard !witnessCheck segwitHeight malleated0

/-- The same block with a valid commitment (`:326-332`). -/
def malleated1 : Block :=
  blockWith
    [segwitCoinbase [zeroReserved.val] [commitmentOutput (validCommitment [witnessSpend 0])],
      witnessSpend 0]

#guard witnessCheck segwitHeight malleated1
#guard (blockStatelessRule segwitHeight).check (segwitHeight, malleated1) == false
-- The composed rule still rejects it: Core's test gives the second
-- transaction a single null-prevout input, so `IsCoinBase` classifies it as a
-- second coinbase (`bad-cb-multiple`), and it has no outputs. Core's
-- `IsBlockMutated` checks neither.
#guard !coinbaseUniqueRule.check malleated1
#guard merkleRule.check malleated1 && blockWeightRule.check malleated1

/-- The witness of the second transaction changed and the header kept
(`:334-344`). -/
def malleated2 : Block :=
  { malleated1 with
    txs := ⟨[segwitCoinbase [zeroReserved.val]
      [commitmentOutput (validCommitment [witnessSpend 0])], witnessSpend 1], by decide⟩ }

-- The txids, so the merkle root, are unchanged; the commitment no longer matches.
#guard merkleRule.check malleated2
#guard !witnessCheck segwitHeight malleated2

/-- The commitment recomputed for the changed witness (`:345-350`). -/
def malleated3 : Block :=
  blockWith
    [segwitCoinbase [zeroReserved.val] [commitmentOutput (validCommitment [witnessSpend 1])],
      witnessSpend 1]

#guard witnessCheck segwitHeight malleated3

/-- The coinbase witness removed (`:352-359`): the coinbase is now witness-free. -/
def malleated4 : Block :=
  blockWith [legacyCoinbase [commitmentOutput (validCommitment [witnessSpend 1])], witnessSpend 1]

-- `bad-witness-nonce-size`: the coinbase has no reserved value.
#guard malleated4.witnessReservedValue? == none
#guard malleated4.recordedWitnessCommitment?.isSome
#guard !witnessCheck segwitHeight malleated4

/-! ## Further witness cases -/

-- `bad-witness-nonce-size`: a 31-byte reserved value.
#guard !witnessCheck segwitHeight
  (blockWith [segwitCoinbase [List.replicate 31 0] [commitmentOutput (validCommitment [])]])
-- `bad-witness-nonce-size`: a witness stack of two items.
#guard !witnessCheck segwitHeight
  (blockWith [segwitCoinbase [zeroReserved.val, [1]] [commitmentOutput (validCommitment [])]])
-- A coinbase alone with a valid commitment and reserved value passes.
#guard witnessCheck segwitHeight
  (blockWith [segwitCoinbase [zeroReserved.val] [commitmentOutput (validCommitment [])]])
-- Before activation a valid commitment does not license witness data:
-- `unexpected-witness`, following Core's control flow.
#guard !witnessCheck (segwitHeight - 1) malleated1
-- Before activation a commitment-shaped output without witness data passes;
-- the same block at activation fails `bad-witness-nonce-size`.
#guard witnessCheck (segwitHeight - 1)
  (blockWith [legacyCoinbase [commitmentOutput zeroReserved]])
#guard !witnessCheck segwitHeight (blockWith [legacyCoinbase [commitmentOutput zeroReserved]])
-- After activation, without a commitment output, witness data is rejected:
-- `unexpected-witness`. Without witness data the block passes.
#guard !witnessCheck segwitHeight (blockWith [legacyCoinbase [ordinaryOutput], witnessSpend 0])
#guard witnessCheck segwitHeight (blockWith [legacyCoinbase [ordinaryOutput], legacyExample])

/-! ## Size boundaries, run by `lake test` -/

/-- `n` zero bytes as a script or witness item (`n` is taken modulo `2 ^ 32`,
which leaves every size used here unchanged). -/
def zeroBytes (n : Nat) : CountedList UInt8 :=
  ⟨List.replicate (n % 2 ^ 32) 0, by simp; omega⟩

/-- A legacy transaction with one ordinary input, `k` outputs whose
scriptPubKeys are 200 zero bytes, and a last output whose scriptPubKey is
`r` zero bytes. The bytes are spread over many outputs because the encoder
recurses once per byte of a single script. -/
def bigOutputTx (k r : Nat) : Tx :=
  let outputs : List TxOut :=
    List.replicate (k % 2 ^ 32) { value := 0, scriptPubKey := ⟨zeroBytes 200⟩ }
      ++ [{ value := 0, scriptPubKey := ⟨zeroBytes r⟩ }]
  legacyTx [ordinaryInput] outputs
    (inputsNonempty := by simp) (inputsBound := by simp)
    (outputsBound := by simp [outputs]; omega)

/-- A SegWit transaction with one ordinary input whose witness is `k` items
of 200 zero bytes and a last item of `r` zero bytes, and the ordinary
output. -/
def bigWitnessTx (k r : Nat) : Tx :=
  let items : List (CountedList UInt8) :=
    List.replicate (k % 2 ^ 32) (zeroBytes 200) ++ [zeroBytes r]
  let input : SegwitInput :=
    { input := ordinaryInput
      witness := ⟨items, by simp [items]; omega⟩ }
  .segwit 1 ⟨[input], by simp⟩ ⟨[ordinaryOutput], by simp⟩ 0
    ⟨input, by simp, by simp [WitnessStack.NonEmpty, input, items]⟩

/-- The block of `goodCoinbase` and the given transaction. -/
def boundaryBlock (tx : Tx) : Block := blockWith [goodCoinbase, tx]

/-- The size boundary cases. A witness sized so that the weight is exactly
4,000,000 passes `bad-blk-weight`, and one more witness byte fails it, while
`bad-blk-length` passes in both: the stripped-size clause does not imply the
weight bound. Outputs sized so that the stripped size is exactly 1,000,000
bytes pass both rules, and one more byte fails both: the stripped-size
clause and the weight bound fail together, as
`Block.strippedSize_bound_of_weight_le` requires. The item and output counts
are computed from a first measurement, and the exact sizes are then checked. -/
def boundaryChecks : Bool :=
  -- Each 200-byte witness item adds 201 weight units; the item count's
  -- CompactSize grows by two bytes past 252 items.
  let w0 := (boundaryBlock (bigWitnessTx 0 0)).weight
  let kW0 := (4_000_000 - w0) / 201
  let kW := if (boundaryBlock (bigWitnessTx kW0 0)).weight ≤ 4_000_000 then kW0 else kW0 - 1
  let rW := 4_000_000 - (boundaryBlock (bigWitnessTx kW 0)).weight
  let atW := boundaryBlock (bigWitnessTx kW rW)
  let overW := boundaryBlock (bigWitnessTx kW (rW + 1))
  -- Each 200-byte output adds 209 stripped bytes.
  let s0 := (boundaryBlock (bigOutputTx 0 0)).strippedSize
  let kS0 := (1_000_000 - s0) / 209
  let kS := if (boundaryBlock (bigOutputTx kS0 0)).strippedSize ≤ 1_000_000 then kS0 else kS0 - 1
  let rS := 1_000_000 - (boundaryBlock (bigOutputTx kS 0)).strippedSize
  let atS := boundaryBlock (bigOutputTx kS rS)
  let overS := boundaryBlock (bigOutputTx kS (rS + 1))
  rW < 252 && rS < 252
    && atW.weight == 4_000_000 && blockWeightRule.check atW && blockLengthRule.check atW
    && overW.weight == 4_000_001 && !blockWeightRule.check overW && blockLengthRule.check overW
    && atS.strippedSize == 1_000_000 && atS.weight == 4_000_000
    && blockLengthRule.check atS && blockWeightRule.check atS
    && overS.strippedSize == 1_000_001
    && !blockLengthRule.check overS && !blockWeightRule.check overS

/-- Run `boundaryChecks` and report the result. -/
def checkBoundaries : IO Bool := do
  if boundaryChecks then
    IO.println "block size boundaries: weight 4,000,000 and stripped size 1,000,000 checked"
    return true
  else
    IO.eprintln "block size boundaries: FAILED"
    return false

end Tests.BlockRules
