import BtcLean.Consensus.HeaderChain.Params
import BtcLean.Consensus.Pow.Retarget
/-!
  # Testnet4 parameters

  Bitcoin Core v28.0's `CTestNet4Params` (`src/kernel/chainparams.cpp:308-402`)
  transcribed into the tree's parameter structures: `PowParams.testnet4`,
  `ScriptFlagParams.testnet4`, `ChainParams.testnet4`, and
  `HeaderChainParams.testnet4`.

  * Proof of work (`chainparams.cpp:322-327`): the limit `00000000ffff…ff`
    (`2 ^ 224 - 1`), a timespan of 14 days, a spacing of 600 seconds,
    `fPowAllowMinDifficultyBlocks` and `enforce_BIP94` set,
    `fPowNoRetargeting` clear. `PowParams.calculateNextWorkRequired`
    already starts a retarget from the first block of the period under
    `enforce_BIP94`. The other half of BIP94, the timewarp check Core makes
    in `ContextualCheckBlockHeader` (`src/validation.cpp:4186-4195`), is in
    `Networks/Timewarp.lean`.
  * Script flags (`chainparams.cpp:315-320`): BIP66, BIP65, CSV and segwit
    all at height 1, and no exception.
  * Chain parameters (`chainparams.cpp:314-316, 353-364`): a halving interval
    of 210,000, BIP34 at height 1 with `BIP34Hash` the zero hash, and the
    genesis block `CreateGenesisBlock(testnet4_genesis_msg,
    testnet4_genesis_script, 1714777860, 393743547, 0x1d00ffff, 1,
    50 * COIN)`. Its coinbase scriptSig is
    `CScript() << 486604799 << CScriptNum(4) << <message>`, where the
    message is the 76 bytes of
    "03/May/2024 000000000000000000001ebd58c244970b3aa9d783bb001011fbe8ea8e98e00e";
    a push of 76 bytes is above 75, so `CScript` writes it as
    `OP_PUSHDATA1 0x4c` followed by the bytes. Its one output pays 50 BTC to
    `CScript() << <33 zero bytes> << OP_CHECKSIG`, serialized as `21`, the
    33 zero bytes, and `ac`.
  * BIP30: the exception list and limit are mainnet's, because Core's
    `IsBIP30Repeat` and `BIP34_IMPLIES_BIP30_LIMIT` read no chain parameter
    (`validation.cpp:2533, 6304-6308`). With `BIP34Hash` zero, the ancestor
    at height 1 never has that hash, so Core and `ChainParams.Bip30Enforced`
    check BIP30 at every height of testnet4.

  Checked claims:
  * `ChainParams.testnet4Genesis_hash`: the header of `testnet4Genesis`
    hashes to Core's asserted testnet4 `hashGenesisBlock`.
  * `ChainParams.testnet4Genesis_merkleRoot`: its merkle root field holds
    Core's asserted merkle root, which is the txid of its one transaction.
  * `PowParams.testnet4_interval`, `PowParams.testnet4_powLimitCompact`,
    `PowParams.testnet4_retargetBounded`: the interval is 2016 blocks, the
    compact limit is `0x1d00ffff`, and the parameters satisfy
    `RetargetBounded`.
  * `HeaderChainParams.testnet4_genesis_proofOfWork`: the testnet4 genesis
    header satisfies the testnet4 proof-of-work rule.
-/

namespace BtcLean.Consensus

open BtcLean.Script BtcLean.Consensus.Pow

/-- Bitcoin Core v28.0's testnet4 proof-of-work values (`CTestNet4Params`,
`kernel/chainparams.cpp:322-327`). -/
def PowParams.testnet4 : PowParams where
  powLimit := 2 ^ 224 - 1
  targetTimespan := 14 * 24 * 60 * 60
  targetSpacing := 10 * 60
  allowMinDifficultyBlocks := true
  noRetargeting := false
  enforceBip94 := true

/-- The testnet4 difficulty adjustment interval is 2016 blocks. -/
theorem PowParams.testnet4_interval : PowParams.testnet4.interval = 2016 := rfl

/-- The compact encoding of the testnet4 limit is `0x1d00ffff`. -/
theorem PowParams.testnet4_powLimitCompact : PowParams.testnet4.powLimitCompact = 0x1d00ffff :=
  PowParams.mainnet_powLimitCompact

/-- The testnet4 parameters satisfy `RetargetBounded`. -/
theorem PowParams.testnet4_retargetBounded : PowParams.testnet4.RetargetBounded := by
  refine ⟨by decide, by decide, by decide, fun h => absurd h (by decide)⟩

/-- Bitcoin Core v28.0's testnet4 script flag values (`CTestNet4Params`,
`kernel/chainparams.cpp:317-320`): every buried script deployment at height
1, and no exception. -/
def ScriptFlagParams.testnet4 : ScriptFlagParams where
  derSigHeight := 1
  checkLockTimeVerifyHeight := 1
  checkSequenceVerifyHeight := 1
  segwitHeight := 1
  exceptions := []

namespace ChainParams

/-- The 76 bytes of the testnet4 genesis message,
"03/May/2024 000000000000000000001ebd58c244970b3aa9d783bb001011fbe8ea8e98e00e"
(`chainparams.cpp:353`). -/
def testnet4GenesisMessage : List UInt8 :=
  [0x30, 0x33, 0x2f, 0x4d, 0x61, 0x79, 0x2f, 0x32, 0x30, 0x32, 0x34, 0x20, 0x30, 0x30, 0x30,
    0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30,
    0x30, 0x30, 0x31, 0x65, 0x62, 0x64, 0x35, 0x38, 0x63, 0x32, 0x34, 0x34, 0x39, 0x37, 0x30,
    0x62, 0x33, 0x61, 0x61, 0x39, 0x64, 0x37, 0x38, 0x33, 0x62, 0x62, 0x30, 0x30, 0x31, 0x30,
    0x31, 0x31, 0x66, 0x62, 0x65, 0x38, 0x65, 0x61, 0x38, 0x65, 0x39, 0x38, 0x65, 0x30, 0x30,
    0x65]

/-- The testnet4 genesis coinbase's input: the null outpoint, the scriptSig
`04 ffff001d 01 04 4c 4c <message>`, and sequence `0xffffffff`
(`chainparams.cpp:43-45, 353`). -/
def testnet4GenesisInput : TxIn where
  prevout := OutPoint.null
  scriptSig :=
    ⟨⟨[0x04, 0xff, 0xff, 0x00, 0x1d, 0x01, 0x04, 0x4c, 0x4c] ++ testnet4GenesisMessage, by decide⟩⟩
  sequence := 0xffffffff

/-- The testnet4 genesis coinbase's output: 50 BTC to
`<33 zero bytes> OP_CHECKSIG` (`chainparams.cpp:46-47, 354`). -/
def testnet4GenesisOutput : TxOut where
  value := 5_000_000_000
  scriptPubKey := ⟨⟨[0x21] ++ List.replicate 33 0 ++ [0xac], by decide⟩⟩

/-- The body of the testnet4 genesis coinbase: version 1, one input, one
output, lock time 0 (`chainparams.cpp:41-47`). -/
def testnet4GenesisCoinbaseBody : TxBody where
  version := 1
  inputs := ⟨[testnet4GenesisInput], by decide⟩
  outputs := ⟨[testnet4GenesisOutput], by decide⟩
  lockTime := 0

/-- Core's asserted testnet4 genesis merkle root,
`7aa0a7ae1e223414cb807e40cd57e667b718e42aaf9306db9102fe28912b7b4e`, in wire
order (`chainparams.cpp:364`). -/
def testnet4GenesisMerkleRoot : Hash256 :=
  ⟨[0x4e, 0x7b, 0x2b, 0x91, 0x28, 0xfe, 0x02, 0x91, 0xdb, 0x06, 0x93, 0xaf, 0x2a, 0xe4, 0x18, 0xb7,
    0x67, 0xe6, 0x57, 0xcd, 0x40, 0x7e, 0x80, 0xcb, 0x14, 0x34, 0x22, 0x1e, 0xae, 0xa7, 0xa0, 0x7a],
    rfl⟩

/-- Core's asserted testnet4 `hashGenesisBlock`,
`00000000da84f2bafbbc53dee25a72ae507ff4914b867c565be350b0da8bf043`, in wire
order (`chainparams.cpp:363`). -/
def testnet4GenesisHash : Hash256 :=
  ⟨[0x43, 0xf0, 0x8b, 0xda, 0xb0, 0x50, 0xe3, 0x5b, 0x56, 0x7c, 0x86, 0x4b, 0x91, 0xf4, 0x7f, 0x50,
    0xae, 0x72, 0x5a, 0xe2, 0xde, 0x53, 0xbc, 0xfb, 0xba, 0xf2, 0x84, 0xda, 0x00, 0x00, 0x00, 0x00],
    rfl⟩

/-- The testnet4 genesis block, as `CreateGenesisBlock(testnet4_genesis_msg,
testnet4_genesis_script, 1714777860, 393743547, 0x1d00ffff, 1, 50 * COIN)`
builds it (`chainparams.cpp:353-361`). -/
def testnet4Genesis : Block where
  header :=
    { version := 1
      prevBlockHash := 0
      merkleRoot := testnet4GenesisMerkleRoot
      time := 1714777860
      bits := 0x1d00ffff
      nonce := 393743547 }
  txs := ⟨[Tx.legacy testnet4GenesisCoinbaseBody (by simp [testnet4GenesisCoinbaseBody])],
    by decide⟩

/-- The header of the testnet4 genesis block hashes to Core's asserted
`hashGenesisBlock`, `00000000da84f2…f043`. -/
theorem testnet4Genesis_hash : testnet4Genesis.header.hash = testnet4GenesisHash := by
  decide +kernel

/-- The merkle root field of the testnet4 genesis block, Core's asserted
`7aa0a7…7b4e`, is the txid of its one transaction, the testnet4 genesis
coinbase. -/
theorem testnet4Genesis_merkleRoot :
    testnet4Genesis.header.merkleRoot = testnet4GenesisCoinbaseBody.txid := by
  decide +kernel

/-- Bitcoin Core v28.0's testnet4 parameters (`CTestNet4Params`,
`kernel/chainparams.cpp:314-320, 355`). The BIP30 exception list and limit
are mainnet's, because Core's `IsBIP30Repeat` and
`BIP34_IMPLIES_BIP30_LIMIT` are the same on every network
(`validation.cpp:2533, 6304-6308`). -/
def testnet4 : ChainParams where
  genesis := testnet4Genesis
  subsidyHalvingInterval := 210000
  bip34Height := 1
  bip34Hash := 0
  bip30Repeats := mainnet.bip30Repeats
  bip34ImpliesBip30Limit := mainnet.bip34ImpliesBip30Limit
  scriptFlags := ScriptFlagParams.testnet4

end ChainParams

namespace HeaderChainParams

/-- Bitcoin Core v28.0's testnet4 header chain parameters. -/
def testnet4 : HeaderChainParams := ofChainParams PowParams.testnet4 ChainParams.testnet4

/-- The testnet4 genesis header hashes to Core's asserted
`hashGenesisBlock`. -/
theorem testnet4_genesis_hash : testnet4.genesis.hash = ChainParams.testnet4GenesisHash :=
  ChainParams.testnet4Genesis_hash

/-- The testnet4 genesis header satisfies the testnet4 proof-of-work rule:
its bits `0x1d00ffff` pass the range check and its hash is at most the
target. -/
theorem testnet4_genesis_proofOfWork : testnet4.pow.proofOfWorkRule.Holds testnet4.genesis := by
  apply (testnet4.pow.proofOfWorkRule.check_iff _).mp
  change PowParams.testnet4.checkProofOfWork testnet4.genesis.hash 0x1d00ffff = true
  rw [testnet4_genesis_hash]
  decide +kernel

end HeaderChainParams

end BtcLean.Consensus
