import BtcLean.Consensus.HeaderChain.Params
import BtcLean.Consensus.Pow.Retarget
/-!
  # Default signet parameters

  Bitcoin Core v28.0's `SigNetParams` with no `-signetchallenge` option, the
  default public signet (`src/kernel/chainparams.cpp:407-517`), transcribed
  into the tree's parameter structures: `PowParams.signet`,
  `ScriptFlagParams.signet`, `ChainParams.signet`, and
  `HeaderChainParams.signet`.

  * Proof of work (`chainparams.cpp:461-469`): the limit
    `00000377ae00…00`, which is `0x377ae * 2 ^ 216`, a timespan of 14 days,
    a spacing of 600 seconds, and all three flags clear. Signet retargets as
    mainnet does.
  * Script flags (`chainparams.cpp:455-460`): BIP66, BIP65, CSV and segwit
    all at height 1, and no exception.
  * Chain parameters (`chainparams.cpp:454-456, 490-493`): a halving interval
    of 210,000, BIP34 at height 1 with `BIP34Hash` the zero hash, and the
    genesis block `CreateGenesisBlock(1598918400, 52613770, 0x1e0377ae, 1,
    50 * COIN)`, which has mainnet's coinbase transaction and merkle root.
  * BIP30: the exception list and limit are mainnet's, because Core's
    `IsBIP30Repeat` and `BIP34_IMPLIES_BIP30_LIMIT` read no chain parameter
    (`validation.cpp:2533, 6304-6308`).
  * The challenge (`chainparams.cpp:415, 452-453`): `signetChallenge` is
    `some` of the default challenge script `defaultSignetChallenge`, a
    1-of-2 bare multisig, so the signet block-solution rule
    `signetSolutionRule` (`Consensus/SignetSolution.lean`, Core's
    `CheckSignetBlockSolution`, called from `CheckBlock` with
    `bad-signet-blksig`) is a conjunct of `BlockConnects` with these
    parameters.

  Checked claims:
  * `ChainParams.signetGenesis_hash`: the header of `signetGenesis` hashes
    to Core's asserted signet `hashGenesisBlock`.
  * `ChainParams.signetGenesis_merkleRoot`: its merkle root field is the txid
    of its one transaction.
  * `PowParams.signet_interval`, `PowParams.signet_powLimitCompact`,
    `PowParams.signet_retargetBounded`: the interval is 2016 blocks, the
    compact limit is `0x1e0377ae`, and the parameters satisfy
    `RetargetBounded` (the limit times four timespans is below `2 ^ 256`,
    which Core's `pow_tests` sanity check asks).
  * `HeaderChainParams.signet_genesis_proofOfWork`: the signet genesis header
    satisfies the signet proof-of-work rule.
-/

namespace BtcLean.Consensus

open BtcLean.Script BtcLean.Consensus.Pow

/-- Bitcoin Core v28.0's default signet proof-of-work values (`SigNetParams`,
`kernel/chainparams.cpp:461-469`). -/
def PowParams.signet : PowParams where
  powLimit := 0x377ae * 2 ^ 216
  targetTimespan := 14 * 24 * 60 * 60
  targetSpacing := 10 * 60
  allowMinDifficultyBlocks := false
  noRetargeting := false
  enforceBip94 := false

/-- The signet difficulty adjustment interval is 2016 blocks. -/
theorem PowParams.signet_interval : PowParams.signet.interval = 2016 := rfl

/-- The compact encoding of the signet limit is `0x1e0377ae`, the bits of the
signet genesis block. -/
theorem PowParams.signet_powLimitCompact : PowParams.signet.powLimitCompact = 0x1e0377ae := by
  have hb : byteLength (0x377ae * 2 ^ 216) = 30 :=
    byteLength_eq (by norm_num) (by norm_num) (by norm_num)
  have hr : rawMantissa (0x377ae * 2 ^ 216) = 0x377ae := by
    rw [rawMantissa_of_three_le (by rw [hb]; norm_num), hb]
    norm_num
  simp only [PowParams.powLimitCompact, PowParams.signet, getCompact, encodedSize,
    encodedMantissa, hr, hb]
  rfl

/-- The signet parameters satisfy `RetargetBounded`. -/
theorem PowParams.signet_retargetBounded : PowParams.signet.RetargetBounded := by
  refine ⟨by decide, by decide, by decide, fun h => absurd h (by decide)⟩

/-- Bitcoin Core v28.0's default signet script flag values (`SigNetParams`,
`kernel/chainparams.cpp:457-460`): every buried script deployment at height
1, and no exception. -/
def ScriptFlagParams.signet : ScriptFlagParams where
  derSigHeight := 1
  checkLockTimeVerifyHeight := 1
  checkSequenceVerifyHeight := 1
  segwitHeight := 1
  exceptions := []

namespace ChainParams

/-- The default signet challenge, `51 21 <key> 21 <key> 52 ae`, a 1-of-2 bare
multisig (`chainparams.cpp:415`). -/
def defaultSignetChallenge : List UInt8 :=
  [0x51, 0x21, 0x03, 0xad, 0x5e, 0x0e, 0xda, 0xd1, 0x8c, 0xb1, 0xf0, 0xfc, 0x0d, 0x28, 0xa3,
    0xd4, 0xf1, 0xf3, 0xe4, 0x45, 0x64, 0x03, 0x37, 0x48, 0x9a, 0xbb, 0x10, 0x40, 0x4f, 0x2d,
    0x1e, 0x08, 0x6b, 0xe4, 0x30, 0x21, 0x03, 0x59, 0xef, 0x50, 0x21, 0x96, 0x4f, 0xe2, 0x2d,
    0x6f, 0x8e, 0x05, 0xb2, 0x46, 0x3c, 0x95, 0x40, 0xce, 0x96, 0x88, 0x3f, 0xe3, 0xb2, 0x78,
    0x76, 0x0f, 0x04, 0x8f, 0x51, 0x89, 0xf2, 0xe6, 0xc4, 0x52, 0xae]

/-- Core's asserted signet `hashGenesisBlock`,
`00000008819873e925422c1ff0f99f7cc9bbb232af63a077a480a3633bee1ef6`, in wire
order (`chainparams.cpp:492`). -/
def signetGenesisHash : Hash256 :=
  ⟨[0xf6, 0x1e, 0xee, 0x3b, 0x63, 0xa3, 0x80, 0xa4, 0x77, 0xa0, 0x63, 0xaf, 0x32, 0xb2, 0xbb, 0xc9,
    0x7c, 0x9f, 0xf9, 0xf0, 0x1f, 0x2c, 0x42, 0x25, 0xe9, 0x73, 0x98, 0x81, 0x08, 0x00, 0x00, 0x00],
    rfl⟩

/-- The signet genesis block, as `CreateGenesisBlock(1598918400, 52613770,
0x1e0377ae, 1, 50 * COIN)` builds it (`chainparams.cpp:490`): mainnet's
coinbase transaction and merkle root, with the signet time, bits and
nonce. -/
def signetGenesis : Block where
  header :=
    { version := 1
      prevBlockHash := 0
      merkleRoot := mainnetGenesisMerkleRoot
      time := 1598918400
      bits := 0x1e0377ae
      nonce := 52613770 }
  txs := ⟨[Tx.legacy genesisCoinbaseBody (by simp [genesisCoinbaseBody])], by decide⟩

/-- The header of the signet genesis block hashes to Core's asserted
`hashGenesisBlock`, `00000008819873…1ef6`. -/
theorem signetGenesis_hash : signetGenesis.header.hash = signetGenesisHash := by
  decide +kernel

/-- The merkle root field of the signet genesis block is the txid of its one
transaction. -/
theorem signetGenesis_merkleRoot :
    signetGenesis.header.merkleRoot = genesisCoinbaseBody.txid :=
  mainnetGenesis_merkleRoot

/-- Bitcoin Core v28.0's default signet parameters (`SigNetParams`,
`kernel/chainparams.cpp:452-460, 490`). The BIP30 exception list and limit
are mainnet's, because Core's `IsBIP30Repeat` and
`BIP34_IMPLIES_BIP30_LIMIT` are the same on every network
(`validation.cpp:2533, 6304-6308`). The challenge is the default one. -/
def signet : ChainParams where
  genesis := signetGenesis
  subsidyHalvingInterval := 210000
  bip34Height := 1
  bip34Hash := 0
  bip30Repeats := mainnet.bip30Repeats
  bip34ImpliesBip30Limit := mainnet.bip34ImpliesBip30Limit
  scriptFlags := ScriptFlagParams.signet
  signetChallenge := some ⟨⟨defaultSignetChallenge, by decide⟩⟩

end ChainParams

namespace HeaderChainParams

/-- Bitcoin Core v28.0's default signet header chain parameters. -/
def signet : HeaderChainParams := ofChainParams PowParams.signet ChainParams.signet

/-- The signet genesis header hashes to Core's asserted
`hashGenesisBlock`. -/
theorem signet_genesis_hash : signet.genesis.hash = ChainParams.signetGenesisHash :=
  ChainParams.signetGenesis_hash

/-- The signet genesis header satisfies the signet proof-of-work rule: its
bits `0x1e0377ae` pass the range check and its hash is at most the
target. -/
theorem signet_genesis_proofOfWork : signet.pow.proofOfWorkRule.Holds signet.genesis := by
  apply (signet.pow.proofOfWorkRule.check_iff _).mp
  change PowParams.signet.checkProofOfWork signet.genesis.hash 0x1e0377ae = true
  rw [signet_genesis_hash]
  decide +kernel

end HeaderChainParams

end BtcLean.Consensus
