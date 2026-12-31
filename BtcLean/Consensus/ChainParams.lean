import BtcLean.Block.Block
import BtcLean.Block.BlockHash
import BtcLean.Transaction.Txid
import BtcLean.Consensus.Activation.ScriptFlags
/-!
  # Chain parameters for block acceptance

  `ChainParams` collects the consensus parameters that block acceptance reads
  and that no other module owns: the genesis block, the BIP34 activation
  height and hash, the subsidy halving interval, the two BIP30 exception
  blocks, the height from which BIP30 is checked again, the script flag
  parameters of `ScriptFlagParams`, held as one field so their heights
  are stated once, the signet challenge and an optional Waystone activation
  height. No network preset activates the proposed fork. The proof-of-work
  layer supplies `powLimit`, the target timespan and spacing.

  `ChainParams.mainnet` holds Bitcoin Core v28.0's mainnet values:

  * `genesis` is the block `CreateGenesisBlock(1231006505, 2083236893,
    0x1d00ffff, 1, 50 * COIN)` builds (`src/kernel/chainparams.cpp:39-58,
    71-76, 135`): version 1, a null previous hash, time 1231006505, bits
    `0x1d00ffff`, nonce 2083236893, and one transaction. That transaction has
    version 1, lock time 0, one input with the null outpoint and sequence
    `0xffffffff`, and one 50 BTC output paying
    `CScript() << <65-byte key> << OP_CHECKSIG`. Its scriptSig is
    `CScript() << 486604799 << CScriptNum(4) << <the Times headline>`,
    which serializes as `04 ffff001d`, `01 04` and `45` followed by the 69
    headline bytes. The merkle root field holds Core's asserted value
    `4a5e1e…a33b` (`chainparams.cpp:138`). `mainnetGenesisHash` is Core's
    asserted `hashGenesisBlock`, `000000000019d6…e26f`
    (`chainparams.cpp:136-137`).
  * `subsidyHalvingInterval` is 210,000 (`chainparams.cpp:87`).
  * `bip34Height` is 227,931 and `bip34Hash` is `000000000000024b…08b8`
    (`chainparams.cpp:92-93`).
  * `bip30Repeats` lists the two blocks `IsBIP30Repeat` exempts from BIP30,
    91,842 and 91,880 (`src/validation.cpp:6304-6308`).
  * `bip34ImpliesBip30Limit` is 1,983,702. In Core this is the
    `static constexpr int BIP34_IMPLIES_BIP30_LIMIT` inside `ConnectBlock`
    (`validation.cpp:2533`), the same on every chain; it is a field here so
    the rule that reads it takes all its numbers from one record.
  * `scriptFlags` is `ScriptFlagParams.mainnet`.
  * `signetChallenge` is `none`: mainnet is not a signet, so Core's
    `CheckSignetBlockSolution` does not run (`consensus.signet_blocks` is
    false, `chainparams.cpp:85-86`).

  Hashes are stored in wire order, the reverse of their display hex. The two
  genesis theorems are checked by the kernel evaluating double SHA-256
  (`decide +kernel`), so they carry no axiom beyond those the codec laws
  already use. `Tests/ChainParams.lean` also checks that `mainnet.genesis`
  encodes to the genesis bytes of `Tests/GoldenVectors.lean` and that the
  scriptSig and output script are the serializations of Core's `CScript`
  expressions.

  Checked claims:
  * `ChainParams.mainnetGenesis_hash`: the header of `mainnetGenesis` hashes
    to Core's asserted `hashGenesisBlock`.
  * `ChainParams.mainnetGenesis_merkleRoot`: the merkle root field of
    `mainnetGenesis` is the txid of its one transaction, which is the merkle
    root of a one-transaction block.
-/

namespace BtcLean.Consensus

/-- The consensus parameters of a chain that block acceptance reads, other
than the proof-of-work parameters. -/
structure ChainParams where
  /-- The genesis block (`CChainParams::genesis`). -/
  genesis : Block
  /-- The number of blocks between subsidy halvings
  (`nSubsidyHalvingInterval`). -/
  subsidyHalvingInterval : Nat
  /-- The first height whose coinbase must begin with its height
  (`BIP34Height`). -/
  bip34Height : Nat
  /-- The hash of the block at `bip34Height` (`BIP34Hash`), in wire order. -/
  bip34Hash : Hash256
  /-- The `(height, hash)` pairs of the blocks exempt from BIP30
  (`IsBIP30Repeat`); hashes in wire order. -/
  bip30Repeats : List (Nat × Hash256)
  /-- The height from which BIP30 is checked whatever BIP34 implies
  (`BIP34_IMPLIES_BIP30_LIMIT`). -/
  bip34ImpliesBip30Limit : Nat
  /-- The parameters `GetBlockScriptFlags` reads: the buried script
  deployment heights and the script flag exceptions. -/
  scriptFlags : ScriptFlagParams
  /-- The signet challenge script (`signet_challenge`), present exactly on a
  signet (`signet_blocks`); `none` on every other network, where the signet
  block-solution check does not run. -/
  signetChallenge : Option Script := none
  /-- The first block that enforces Waystone and Wayscript. The drafts leave
  deployment open, so every existing network defaults to disabled. -/
  waystoneHeight : Option Nat := none

namespace ChainParams

/-- The 69 bytes of the Times headline in the genesis coinbase,
"The Times 03/Jan/2009 Chancellor on brink of second bailout for banks"
(`chainparams.cpp:73`). -/
def genesisTimestamp : List UInt8 :=
  [0x54, 0x68, 0x65, 0x20, 0x54, 0x69, 0x6d, 0x65, 0x73, 0x20, 0x30, 0x33, 0x2f, 0x4a, 0x61,
    0x6e, 0x2f, 0x32, 0x30, 0x30, 0x39, 0x20, 0x43, 0x68, 0x61, 0x6e, 0x63, 0x65, 0x6c, 0x6c,
    0x6f, 0x72, 0x20, 0x6f, 0x6e, 0x20, 0x62, 0x72, 0x69, 0x6e, 0x6b, 0x20, 0x6f, 0x66, 0x20,
    0x73, 0x65, 0x63, 0x6f, 0x6e, 0x64, 0x20, 0x62, 0x61, 0x69, 0x6c, 0x6f, 0x75, 0x74, 0x20,
    0x66, 0x6f, 0x72, 0x20, 0x62, 0x61, 0x6e, 0x6b, 0x73]

/-- The 65-byte uncompressed public key the genesis output pays
(`chainparams.cpp:74`). -/
def genesisOutputKey : List UInt8 :=
  [0x04, 0x67, 0x8a, 0xfd, 0xb0, 0xfe, 0x55, 0x48, 0x27, 0x19, 0x67, 0xf1, 0xa6, 0x71, 0x30,
    0xb7, 0x10, 0x5c, 0xd6, 0xa8, 0x28, 0xe0, 0x39, 0x09, 0xa6, 0x79, 0x62, 0xe0, 0xea, 0x1f,
    0x61, 0xde, 0xb6, 0x49, 0xf6, 0xbc, 0x3f, 0x4c, 0xef, 0x38, 0xc4, 0xf3, 0x55, 0x04, 0xe5,
    0x1e, 0xc1, 0x12, 0xde, 0x5c, 0x38, 0x4d, 0xf7, 0xba, 0x0b, 0x8d, 0x57, 0x8a, 0x4c, 0x70,
    0x2b, 0x6b, 0xf1, 0x1d, 0x5f]

/-- The genesis coinbase's input: the null outpoint, the scriptSig
`04 ffff001d 01 04 45 <headline>`, and sequence `0xffffffff`
(`chainparams.cpp:43-45`). -/
def genesisInput : TxIn where
  prevout := OutPoint.null
  scriptSig := ⟨⟨[0x04, 0xff, 0xff, 0x00, 0x1d, 0x01, 0x04, 0x45] ++ genesisTimestamp, by decide⟩⟩
  sequence := 0xffffffff

/-- The genesis coinbase's output: 50 BTC to `<key> OP_CHECKSIG`
(`chainparams.cpp:46-47, 74`). -/
def genesisOutput : TxOut where
  value := 5_000_000_000
  scriptPubKey := ⟨⟨[0x41] ++ genesisOutputKey ++ [0xac], by decide⟩⟩

/-- The body of the genesis coinbase: version 1, one input, one output, lock
time 0 (`chainparams.cpp:41-47`). -/
def genesisCoinbaseBody : TxBody where
  version := 1
  inputs := ⟨[genesisInput], by decide⟩
  outputs := ⟨[genesisOutput], by decide⟩
  lockTime := 0

/-- Core's asserted genesis merkle root,
`4a5e1e4baab89f3a32518a88c31bc87f618f76673e2cc77ab2127b7afdeda33b`, in wire
order (`chainparams.cpp:138`). -/
def mainnetGenesisMerkleRoot : Hash256 :=
  ⟨[0x3b, 0xa3, 0xed, 0xfd, 0x7a, 0x7b, 0x12, 0xb2, 0x7a, 0xc7, 0x2c, 0x3e, 0x67, 0x76, 0x8f, 0x61,
    0x7f, 0xc8, 0x1b, 0xc3, 0x88, 0x8a, 0x51, 0x32, 0x3a, 0x9f, 0xb8, 0xaa, 0x4b, 0x1e, 0x5e, 0x4a],
    rfl⟩

/-- Core's asserted mainnet `hashGenesisBlock`,
`000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f`, in wire
order (`chainparams.cpp:136-137`). -/
def mainnetGenesisHash : Hash256 :=
  ⟨[0x6f, 0xe2, 0x8c, 0x0a, 0xb6, 0xf1, 0xb3, 0x72, 0xc1, 0xa6, 0xa2, 0x46, 0xae, 0x63, 0xf7, 0x4f,
    0x93, 0x1e, 0x83, 0x65, 0xe1, 0x5a, 0x08, 0x9c, 0x68, 0xd6, 0x19, 0x00, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- The mainnet genesis block, as `CreateGenesisBlock(1231006505, 2083236893,
0x1d00ffff, 1, 50 * COIN)` builds it (`chainparams.cpp:39-58, 135`). -/
def mainnetGenesis : Block where
  header :=
    { version := 1
      prevBlockHash := 0
      merkleRoot := mainnetGenesisMerkleRoot
      time := 1231006505
      bits := 0x1d00ffff
      nonce := 2083236893 }
  txs := ⟨[Tx.legacy genesisCoinbaseBody (by simp [genesisCoinbaseBody])], by decide⟩

/-- The header of the mainnet genesis block hashes to Core's asserted
`hashGenesisBlock`, `000000000019d6…e26f`. -/
theorem mainnetGenesis_hash : mainnetGenesis.header.hash = mainnetGenesisHash := by
  decide +kernel

/-- The merkle root field of the mainnet genesis block is the txid of its one
transaction, the genesis coinbase. -/
theorem mainnetGenesis_merkleRoot :
    mainnetGenesis.header.merkleRoot = genesisCoinbaseBody.txid := by
  decide +kernel

/-- The mainnet `BIP34Hash`,
`000000000000024b89b42a942fe0d9fea3bb44ab7bd1b19115dd6a759c0808b8`, in wire
order (`chainparams.cpp:93`). -/
def mainnetBip34Hash : Hash256 :=
  ⟨[0xb8, 0x08, 0x08, 0x9c, 0x75, 0x6a, 0xdd, 0x15, 0x91, 0xb1, 0xd1, 0x7b, 0xab, 0x44, 0xbb, 0xa3,
    0xfe, 0xd9, 0xe0, 0x2f, 0x94, 0x2a, 0xb4, 0x89, 0x4b, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- The hash of mainnet block 91,842, the first `IsBIP30Repeat` block,
`00000000000a4d0a398161ffc163c503763b1f4360639393e0e4c8e300e0caec`, in wire
order (`validation.cpp:6306`). -/
def bip30RepeatHash91842 : Hash256 :=
  ⟨[0xec, 0xca, 0xe0, 0x00, 0xe3, 0xc8, 0xe4, 0xe0, 0x93, 0x93, 0x63, 0x60, 0x43, 0x1f, 0x3b, 0x76,
    0x03, 0xc5, 0x63, 0xc1, 0xff, 0x61, 0x81, 0x39, 0x0a, 0x4d, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- The hash of mainnet block 91,880, the second `IsBIP30Repeat` block,
`00000000000743f190a18c5577a3c2d2a1f610ae9601ac046a38084ccb7cd721`, in wire
order (`validation.cpp:6307`). -/
def bip30RepeatHash91880 : Hash256 :=
  ⟨[0x21, 0xd7, 0x7c, 0xcb, 0x4c, 0x08, 0x38, 0x6a, 0x04, 0xac, 0x01, 0x96, 0xae, 0x10, 0xf6, 0xa1,
    0xd2, 0xc2, 0xa3, 0x77, 0x55, 0x8c, 0xa1, 0x90, 0xf1, 0x43, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- Bitcoin Core v28.0's mainnet parameters (`CMainParams`,
`kernel/chainparams.cpp:87-138`; `validation.cpp:2533, 6304-6308`). -/
def mainnet : ChainParams where
  genesis := mainnetGenesis
  subsidyHalvingInterval := 210000
  bip34Height := 227931
  bip34Hash := mainnetBip34Hash
  bip30Repeats := [(91842, bip30RepeatHash91842), (91880, bip30RepeatHash91880)]
  bip34ImpliesBip30Limit := 1983702
  scriptFlags := ScriptFlagParams.mainnet

end ChainParams

end BtcLean.Consensus
