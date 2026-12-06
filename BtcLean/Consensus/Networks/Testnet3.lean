import BtcLean.Consensus.HeaderChain.Params
import BtcLean.Consensus.Pow.Retarget
/-!
  # Testnet3 parameters

  Bitcoin Core v28.0's `CTestNetParams` (`src/kernel/chainparams.cpp:207-303`)
  transcribed into the tree's parameter structures: `PowParams.testnet3`,
  `ScriptFlagParams.testnet3`, `ChainParams.testnet3`, and
  `HeaderChainParams.testnet3`, built from the other two as
  `HeaderChainParams.mainnet` is.

  * Proof of work (`chainparams.cpp:223-228`): the limit
    `00000000ffff…ff` (`2 ^ 224 - 1`, mainnet's), a timespan of 14 days, a
    spacing of 600 seconds, `fPowAllowMinDifficultyBlocks` set,
    `enforce_BIP94` and `fPowNoRetargeting` clear. The minimum-difficulty
    branch of `GetNextWorkRequired` is already part of
    `PowParams.getNextWorkRequired` (`Pow/Retarget.lean`), so setting the
    flag is all this network needs.
  * Script flags (`chainparams.cpp:214-221`): BIP66 at 330,776, BIP65 at
    581,885, CSV at 770,112, segwit at 834,624, and one exception, the BIP16
    block `00000000dd30457c…32b105`, checked under no flag.
  * Chain parameters (`chainparams.cpp:213, 216-217, 254-257`): a halving
    interval of 210,000, BIP34 at 21,111 with hash `0000000023b3a96d…8ef8`,
    and the genesis block `CreateGenesisBlock(1296688602, 414098458,
    0x1d00ffff, 1, 50 * COIN)`, which has mainnet's coinbase transaction
    and so mainnet's merkle root; only the time and nonce differ.
  * BIP30: Core's `IsBIP30Repeat` (`src/validation.cpp:6304-6308`) reads no
    chain parameter; it compares the block's height and hash with the two
    mainnet blocks on every network, and `BIP34_IMPLIES_BIP30_LIMIT`
    (`validation.cpp:2533`) is one constant. Both are therefore mainnet's
    values here. The two mainnet hashes do not occur on testnet3, so the
    exception never applies there.

  The minimum chain work and the assume-valid hash are node policy and are
  left out, as for mainnet. Hashes are stored in wire order, the reverse of
  their display hex. The genesis theorems are checked by the kernel
  evaluating double SHA-256 (`decide +kernel`).

  Checked claims:
  * `ChainParams.testnet3Genesis_hash`: the header of `testnet3Genesis`
    hashes to Core's asserted testnet3 `hashGenesisBlock`.
  * `ChainParams.testnet3Genesis_merkleRoot`: its merkle root field is the
    txid of its one transaction.
  * `PowParams.testnet3_interval`: the testnet3 difficulty adjustment
    interval is 2016 blocks.
  * `PowParams.testnet3_powLimitCompact`: the compact encoding of the
    testnet3 limit is `0x1d00ffff`.
  * `PowParams.testnet3_retargetBounded`: testnet3 satisfies
    `RetargetBounded`.
  * `HeaderChainParams.testnet3_genesis_proofOfWork`: the testnet3 genesis
    header satisfies the testnet3 proof-of-work rule.
-/

namespace BtcLean.Consensus

open BtcLean.Script BtcLean.Consensus.Pow

/-- Bitcoin Core v28.0's testnet3 proof-of-work values (`CTestNetParams`,
`kernel/chainparams.cpp:223-228`). -/
def PowParams.testnet3 : PowParams where
  powLimit := 2 ^ 224 - 1
  targetTimespan := 14 * 24 * 60 * 60
  targetSpacing := 10 * 60
  allowMinDifficultyBlocks := true
  noRetargeting := false
  enforceBip94 := false

/-- The testnet3 difficulty adjustment interval is 2016 blocks. -/
theorem PowParams.testnet3_interval : PowParams.testnet3.interval = 2016 := rfl

/-- The compact encoding of the testnet3 limit is `0x1d00ffff`. -/
theorem PowParams.testnet3_powLimitCompact : PowParams.testnet3.powLimitCompact = 0x1d00ffff :=
  PowParams.mainnet_powLimitCompact

/-- The testnet3 parameters satisfy `RetargetBounded`. -/
theorem PowParams.testnet3_retargetBounded : PowParams.testnet3.RetargetBounded := by
  refine ⟨by decide, by decide, by decide, fun h => absurd h (by decide)⟩

/-- The testnet3 BIP16 exception block,
`00000000dd30457c001f4095d208cc1296b0eed002427aa599874af7a432b105`, in wire
order (`chainparams.cpp:215`). -/
def ScriptFlagParams.testnet3Bip16ExceptionHash : Hash256 :=
  ⟨[0x05, 0xb1, 0x32, 0xa4, 0xf7, 0x4a, 0x87, 0x99, 0xa5, 0x7a, 0x42, 0x02, 0xd0, 0xee, 0xb0, 0x96,
    0x12, 0xcc, 0x08, 0xd2, 0x95, 0x40, 0x1f, 0x00, 0x7c, 0x45, 0x30, 0xdd, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- Bitcoin Core v28.0's testnet3 script flag values (`CTestNetParams`,
`kernel/chainparams.cpp:214-221`). -/
def ScriptFlagParams.testnet3 : ScriptFlagParams where
  derSigHeight := 330776
  checkLockTimeVerifyHeight := 581885
  checkSequenceVerifyHeight := 770112
  segwitHeight := 834624
  exceptions := [(ScriptFlagParams.testnet3Bip16ExceptionHash, Flags.none)]

namespace ChainParams

/-- Core's asserted testnet3 `hashGenesisBlock`,
`000000000933ea01ad0ee984209779baaec3ced90fa3f408719526f8d77f4943`, in wire
order (`chainparams.cpp:256`). -/
def testnet3GenesisHash : Hash256 :=
  ⟨[0x43, 0x49, 0x7f, 0xd7, 0xf8, 0x26, 0x95, 0x71, 0x08, 0xf4, 0xa3, 0x0f, 0xd9, 0xce, 0xc3, 0xae,
    0xba, 0x79, 0x97, 0x20, 0x84, 0xe9, 0x0e, 0xad, 0x01, 0xea, 0x33, 0x09, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- The testnet3 genesis block, as `CreateGenesisBlock(1296688602, 414098458,
0x1d00ffff, 1, 50 * COIN)` builds it (`chainparams.cpp:254`): mainnet's
coinbase transaction and merkle root, with the testnet3 time and nonce. -/
def testnet3Genesis : Block where
  header :=
    { version := 1
      prevBlockHash := 0
      merkleRoot := mainnetGenesisMerkleRoot
      time := 1296688602
      bits := 0x1d00ffff
      nonce := 414098458 }
  txs := ⟨[Tx.legacy genesisCoinbaseBody (by simp [genesisCoinbaseBody])], by decide⟩

/-- The header of the testnet3 genesis block hashes to Core's asserted
`hashGenesisBlock`, `000000000933ea…4943`. -/
theorem testnet3Genesis_hash : testnet3Genesis.header.hash = testnet3GenesisHash := by
  decide +kernel

/-- The merkle root field of the testnet3 genesis block is the txid of its one
transaction. -/
theorem testnet3Genesis_merkleRoot :
    testnet3Genesis.header.merkleRoot = genesisCoinbaseBody.txid :=
  mainnetGenesis_merkleRoot

/-- The testnet3 `BIP34Hash`,
`0000000023b3a96d3484e5abb3755c413e7d41500f8e2a5c3f0dd01299cd8ef8`, in wire
order (`chainparams.cpp:217`). -/
def testnet3Bip34Hash : Hash256 :=
  ⟨[0xf8, 0x8e, 0xcd, 0x99, 0x12, 0xd0, 0x0d, 0x3f, 0x5c, 0x2a, 0x8e, 0x0f, 0x50, 0x41, 0x7d, 0x3e,
    0x41, 0x5c, 0x75, 0xb3, 0xab, 0xe5, 0x84, 0x34, 0x6d, 0xa9, 0xb3, 0x23, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- Bitcoin Core v28.0's testnet3 parameters (`CTestNetParams`,
`kernel/chainparams.cpp:213-221, 254`). The BIP30 exception list and limit
are mainnet's, because Core's `IsBIP30Repeat` and
`BIP34_IMPLIES_BIP30_LIMIT` are the same on every network
(`validation.cpp:2533, 6304-6308`). -/
def testnet3 : ChainParams where
  genesis := testnet3Genesis
  subsidyHalvingInterval := 210000
  bip34Height := 21111
  bip34Hash := testnet3Bip34Hash
  bip30Repeats := mainnet.bip30Repeats
  bip34ImpliesBip30Limit := mainnet.bip34ImpliesBip30Limit
  scriptFlags := ScriptFlagParams.testnet3

end ChainParams

namespace HeaderChainParams

/-- Bitcoin Core v28.0's testnet3 header chain parameters. -/
def testnet3 : HeaderChainParams := ofChainParams PowParams.testnet3 ChainParams.testnet3

/-- The testnet3 genesis header hashes to Core's asserted
`hashGenesisBlock`. -/
theorem testnet3_genesis_hash : testnet3.genesis.hash = ChainParams.testnet3GenesisHash :=
  ChainParams.testnet3Genesis_hash

/-- The testnet3 genesis header satisfies the testnet3 proof-of-work rule:
its bits `0x1d00ffff` pass the range check and its hash is at most the
target. -/
theorem testnet3_genesis_proofOfWork : testnet3.pow.proofOfWorkRule.Holds testnet3.genesis := by
  apply (testnet3.pow.proofOfWorkRule.check_iff _).mp
  change PowParams.testnet3.checkProofOfWork testnet3.genesis.hash 0x1d00ffff = true
  rw [testnet3_genesis_hash]
  decide +kernel

end HeaderChainParams

end BtcLean.Consensus
