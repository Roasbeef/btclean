import Tests.GoldenVectors
/-!
  # The merkle rule on Bitcoin Core's test cases

  Transcriptions of Bitcoin Core v28.0's merkle test cases that need no
  random data, run against `Consensus.merkleRule` and the transcription
  `Impl.BitcoinCore.computeMerkleRoot` it is stated over.

  From `src/test/merkle_tests.cpp`:

  * `merkle_test_empty_block` (`:253-261`), `merkle_test_oneTx_block`
    (`:263-275`), `merkle_test_OddTxWithRepeatedLastTx_block` (`:277-299`),
    `merkle_test_LeftSubtreeRightSubtree` (`:301-328`) and
    `merkle_test_BlockWitness` (`:330-351`) are all transcribed. Their
    transactions are default `CMutableTransaction`s with only `nLockTime`
    set: version 2, no inputs, no outputs, which is `Tx.empty 2 lockTime`.
  * `merkle_test` (`:183-250`) is skipped: it builds blocks of random
    transactions with `InsecureRand` and compares against an older merkle
    implementation.

  From `src/test/validation_tests.cpp`, `block_malleation` (`:153-361`),
  the merkle part (`:204-307`):

  * The empty block, the single coinbase, the two-transaction block, the
    duplicated pair and the 64-byte coinbase cases are transcribed against
    `merkleRule`.
  * The 64-byte-transaction case (`:258-307`) is transcribed as far as the
    merkle computation: `tx3`'s 64 bytes double-SHA-256 to the merkle root
    of `tx1` and `tx2`, and Core's merkle computation over the single leaf
    is not flagged. `tx3` itself is not a `Tx`: Core decodes it without
    witness parsing, while this repository's decoder is witness-aware and
    reads its third and fourth bytes as a marker and an unknown flag, so it
    rejects the bytes. The test's remaining check, that `IsBlockMutated`
    flags such a block, is Core's non-consensus 64-byte-transaction test
    (`validation.cpp:4117-4125`) and is not part of the merkle rule.

  The witness part of `block_malleation` is in `Tests/BlockRules.lean`.
  These are `#guard`s: they are tested on these inputs, not proved.
-/

namespace Tests.BlockMerkle

open BtcLean BtcLean.Serialize Tests.GoldenVectors

set_option linter.hashCommand false

/-- A header with every field zero except the merkle root. -/
def headerWithRoot (root : Hash256) : BlockHeader :=
  { version := 0, prevBlockHash := 0, merkleRoot := root, time := 0, bits := 0, nonce := 0 }

/-- A block with the given transactions and header merkle root. -/
def blockOf (txs : List Tx) (root : Hash256) (h : txs.length < 2 ^ 64 := by simp) : Block :=
  { header := headerWithRoot root, txs := ⟨txs, h⟩ }

/-- A default `CMutableTransaction` with `nLockTime` set: version 2, no inputs,
no outputs. -/
def coreEmpty (lockTime : UInt32) : Tx := .empty 2 lockTime

/-- Core's merkle computation over a block's txids. -/
def coreRoot (txs : List Tx) : Hash256 × Bool :=
  Impl.BitcoinCore.computeMerkleRoot (txs.map Tx.txid)

/-! ## `merkle_tests.cpp` -/

-- `merkle_test_empty_block`: the root of no transactions is zero and not mutated.
#guard coreRoot [] == (0, false)

-- `merkle_test_oneTx_block`: the root of one transaction is its txid.
#guard coreRoot [coreEmpty 0] == ((coreEmpty 0).txid, false)

-- `merkle_test_OddTxWithRepeatedLastTx_block`: repeating the last of three
-- transactions keeps the root and sets the mutated flag.
#guard !(coreRoot [coreEmpty 0, coreEmpty 1, coreEmpty 2]).2
#guard (coreRoot [coreEmpty 0, coreEmpty 1, coreEmpty 2]).1
  == (coreRoot [coreEmpty 0, coreEmpty 1, coreEmpty 2, coreEmpty 2]).1
#guard (coreRoot [coreEmpty 0, coreEmpty 1, coreEmpty 2, coreEmpty 2]).2

-- `merkle_test_LeftSubtreeRightSubtree`: the root of four transactions is the
-- root over the roots of its two halves.
#guard (coreRoot [coreEmpty 0, coreEmpty 1, coreEmpty 2, coreEmpty 3]).1
  == (Impl.BitcoinCore.computeMerkleRoot
      [(coreRoot [coreEmpty 0, coreEmpty 1]).1, (coreRoot [coreEmpty 2, coreEmpty 3]).1]).1

-- `merkle_test_BlockWitness`: the witness root takes the coinbase leaf as zero.
#guard (blockOf [coreEmpty 0, coreEmpty 1] 0).witnessRoot
  == (Impl.BitcoinCore.computeMerkleRoot [0, (coreEmpty 1).txid]).1

/-! ## `validation_tests.cpp` `block_malleation`, merkle part -/

/-- `create_coinbase_tx()` without a witness (`validation_tests.cpp:174-194`):
one default input (null prevout, empty scriptSig, final sequence), and one
default output whose value is Core's `-1` (all bits set on the wire) with a
38-byte commitment-shaped scriptPubKey of zero commitment bytes. -/
def malleationCoinbase : Tx :=
  .legacy
    { version := 2
      inputs := ⟨[{ prevout := OutPoint.null, scriptSig := ⟨⟨[], by decide⟩⟩,
                    sequence := 0xffffffff }], by decide⟩
      outputs := ⟨[{ value := 0xffffffffffffffff,
                     scriptPubKey := ⟨⟨commitmentHeader ++ List.replicate 32 0, by decide⟩⟩ }],
                  by decide⟩
      lockTime := 0 }
    (by simp)

-- An empty block with root 1 is rejected; with root 0 it passes the merkle rule.
#guard !Consensus.merkleRule.check (blockOf [] 1)
#guard Consensus.merkleRule.check (blockOf [] 0)

-- A single coinbase: rejected unless the root is its txid.
#guard malleationCoinbase.txid != 0
#guard !Consensus.merkleRule.check (blockOf [malleationCoinbase] 0)
#guard Consensus.merkleRule.check (blockOf [malleationCoinbase] malleationCoinbase.txid)

-- Two transactions: rejected with the coinbase's txid as root, accepted with
-- the double-SHA-256 of the two txids.
#guard !Consensus.merkleRule.check
  (blockOf [malleationCoinbase, coreEmpty 0] malleationCoinbase.txid)
#guard Consensus.merkleRule.check
  (blockOf [malleationCoinbase, coreEmpty 0]
    (Merkle.combine malleationCoinbase.txid (coreEmpty 0).txid))

-- A duplicated pair with the root over the two equal txids is rejected by
-- Core's rule, yet satisfies `merkleCommits`: the converse of
-- `Block.merkleCommits_of_merkleChecked` fails on this block.
#guard !Consensus.merkleRule.check
  (blockOf [malleationCoinbase, malleationCoinbase]
    (Merkle.combine malleationCoinbase.txid malleationCoinbase.txid))
#guard decide (blockOf [malleationCoinbase, malleationCoinbase]
    (Merkle.combine malleationCoinbase.txid malleationCoinbase.txid)).merkleCommits

/-- The 64-byte coinbase (`validation_tests.cpp:244-254`): one default input,
one output of value `-1` with a four-byte zero scriptPubKey. -/
def sixtyFourByteCoinbase : Tx :=
  .legacy
    { version := 2
      inputs := ⟨[{ prevout := OutPoint.null, scriptSig := ⟨⟨[], by decide⟩⟩,
                    sequence := 0xffffffff }], by decide⟩
      outputs := ⟨[{ value := 0xffffffffffffffff,
                     scriptPubKey := ⟨⟨[0, 0, 0, 0], by decide⟩⟩ }], by decide⟩
      lockTime := 0 }
    (by simp)

-- Its stripped serialization is 64 bytes, and the block passes the merkle rule.
#guard (Codec.encode sixtyFourByteCoinbase.body).length == 64
#guard decide sixtyFourByteCoinbase.Coinbase
#guard Consensus.merkleRule.check (blockOf [sixtyFourByteCoinbase] sixtyFourByteCoinbase.txid)

/-- `tx1` of the 64-byte-transaction case (`validation_tests.cpp:278`). -/
def malleationTx1Hex : String := "ff204bd0000000000000"

/-- `tx2` of the 64-byte-transaction case (`validation_tests.cpp:280`). -/
def malleationTx2Hex : String := "8ae53c92000000000000"

/-- `tx3` of the 64-byte-transaction case (`validation_tests.cpp:282`). -/
def malleationTx3Hex : String :=
  "cdaf22d00002c6a7f848f8ae4d30054e61dcf3303d6fe01d282163341f06feecc10032b316\
   0fcab87bdfe3ecfb769206ef2d991b92f8a268e423a6ef4d485f06"

-- `tx1` and `tx2` decode as empty transactions; the two-transaction block is
-- accepted with its own root.
#guard match hexBytes? malleationTx1Hex >>= Codec.decode (α := Tx),
    hexBytes? malleationTx2Hex >>= Codec.decode (α := Tx) with
  | some (tx1, []), some (tx2, []) =>
    Consensus.merkleRule.check (blockOf [tx1, tx2] (coreRoot [tx1, tx2]).1)
  | _, _ => false

-- `tx3` is 64 bytes, its double-SHA-256 is the merkle root of `tx1` and `tx2`,
-- and Core's merkle computation over that single leaf returns the same root
-- with the flag clear.
#guard match hexBytes? malleationTx1Hex >>= Codec.decode (α := Tx),
    hexBytes? malleationTx2Hex >>= Codec.decode (α := Tx), hexBytes? malleationTx3Hex with
  | some (tx1, _), some (tx2, _), some tx3 =>
    let txid3 : Hash256 := ⟨Sha256.sha256d tx3, Sha256.sha256d_length _⟩
    tx3.length == 64
      && Merkle.combine tx1.txid tx2.txid == txid3
      && Impl.BitcoinCore.computeMerkleRoot [txid3] == ((coreRoot [tx1, tx2]).1, false)
  | _, _, _ => false

-- The witness-aware decoder rejects `tx3`: after the version it reads the
-- marker `0x00` and the unknown flag `0x02`.
#guard match hexBytes? malleationTx3Hex with
  | some tx3 => (Codec.decode (α := Tx) tx3).isNone
  | none => false

end Tests.BlockMerkle
