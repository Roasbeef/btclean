import BtcLean.Consensus.HeaderChain.Params
import BtcLean.Consensus.Pow.Retarget
/-!
  # Regtest parameters

  Bitcoin Core v28.0's `CRegTestParams` with no `-testactivationheight` or
  `-vbparams` option (`src/kernel/chainparams.cpp:523-651`), transcribed into
  the tree's parameter structures: `PowParams.regtest`,
  `ScriptFlagParams.regtest`, `ChainParams.regtest`, and
  `HeaderChainParams.regtest`. The options let a test node move the buried
  heights and the version-bits parameters (`chainparams.cpp:570-594`); only
  the defaults are transcribed.

  * Proof of work (`chainparams.cpp:539-544`): the limit `7fff…ff`
    (`2 ^ 255 - 1`), a timespan of one day, a spacing of 600 seconds (an
    interval of 144 blocks), and all three flags set:
    `fPowAllowMinDifficultyBlocks`, `enforce_BIP94` and `fPowNoRetargeting`.
    Under `fPowNoRetargeting`, `PowParams.calculateNextWorkRequired` keeps the
    previous bits (`regtest_calculateNextWorkRequired`). Core skips its
    `pow_tests` overflow sanity check on this network for that reason, and
    the parameters do not satisfy `RetargetBounded`: the limit times four
    timespans does not fit in 256 bits. `enforce_BIP94` still turns on the
    timewarp check (`Networks/Timewarp.lean`).
  * Script flags (`chainparams.cpp:532-537`): BIP66, BIP65 and CSV at height
    1, segwit at height 0, and no exception.
  * Chain parameters (`chainparams.cpp:531-533, 596-599`): a halving interval
    of 150, BIP34 at height 1 with `BIP34Hash` the zero hash, and the genesis
    block `CreateGenesisBlock(1296688602, 2, 0x207fffff, 1, 50 * COIN)`,
    which has mainnet's coinbase transaction and merkle root.
  * BIP30: the exception list and limit are mainnet's, because Core's
    `IsBIP30Repeat` and `BIP34_IMPLIES_BIP30_LIMIT` read no chain parameter
    (`validation.cpp:2533, 6304-6308`).

  Checked claims:
  * `ChainParams.regtestGenesis_hash`: the header of `regtestGenesis` hashes
    to Core's asserted regtest `hashGenesisBlock`.
  * `ChainParams.regtestGenesis_merkleRoot`: its merkle root field is the
    txid of its one transaction.
  * `PowParams.regtest_interval`, `PowParams.regtest_powLimitCompact`: the
    interval is 144 blocks and the compact limit is `0x207fffff`.
  * `PowParams.regtest_calculateNextWorkRequired`: a regtest retarget keeps
    the previous header's bits.
  * `HeaderChainParams.regtest_genesis_proofOfWork`: the regtest genesis
    header satisfies the regtest proof-of-work rule.
-/

namespace BtcLean.Consensus

open BtcLean.Script BtcLean.Consensus.Pow

/-- Bitcoin Core v28.0's regtest proof-of-work values (`CRegTestParams`,
`kernel/chainparams.cpp:539-544`). -/
def PowParams.regtest : PowParams where
  powLimit := 2 ^ 255 - 1
  targetTimespan := 24 * 60 * 60
  targetSpacing := 10 * 60
  allowMinDifficultyBlocks := true
  noRetargeting := true
  enforceBip94 := true

/-- The regtest difficulty adjustment interval is 144 blocks. -/
theorem PowParams.regtest_interval : PowParams.regtest.interval = 144 := rfl

/-- The compact encoding of the regtest limit is `0x207fffff`, the bits of the
regtest genesis block. -/
theorem PowParams.regtest_powLimitCompact : PowParams.regtest.powLimitCompact = 0x207fffff := by
  have hb : byteLength (2 ^ 255 - 1) = 32 :=
    byteLength_eq (by norm_num) (by norm_num) (by norm_num)
  have hr : rawMantissa (2 ^ 255 - 1) = 0x7fffff := by
    rw [rawMantissa_of_three_le (by rw [hb]; norm_num), hb]
    norm_num
  simp only [PowParams.powLimitCompact, PowParams.regtest, getCompact, encodedSize,
    encodedMantissa, hr, hb]
  rfl

/-- A regtest retarget keeps the previous header's bits
(`fPowNoRetargeting`, `src/pow.cpp:51-52`). -/
theorem PowParams.regtest_calculateNextWorkRequired (last first : BlockHeader) :
    PowParams.regtest.calculateNextWorkRequired last first = last.bits := rfl

/-- Bitcoin Core v28.0's regtest script flag values (`CRegTestParams`,
`kernel/chainparams.cpp:534-537`): BIP66, BIP65 and CSV at height 1, segwit
at height 0, and no exception. -/
def ScriptFlagParams.regtest : ScriptFlagParams where
  derSigHeight := 1
  checkLockTimeVerifyHeight := 1
  checkSequenceVerifyHeight := 1
  segwitHeight := 0
  exceptions := []

namespace ChainParams

/-- Core's asserted regtest `hashGenesisBlock`,
`0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206`, in wire
order (`chainparams.cpp:598`). -/
def regtestGenesisHash : Hash256 :=
  ⟨[0x06, 0x22, 0x6e, 0x46, 0x11, 0x1a, 0x0b, 0x59, 0xca, 0xaf, 0x12, 0x60, 0x43, 0xeb, 0x5b, 0xbf,
    0x28, 0xc3, 0x4f, 0x3a, 0x5e, 0x33, 0x2a, 0x1f, 0xc7, 0xb2, 0xb7, 0x3c, 0xf1, 0x88, 0x91, 0x0f],
    rfl⟩

/-- The regtest genesis block, as `CreateGenesisBlock(1296688602, 2,
0x207fffff, 1, 50 * COIN)` builds it (`chainparams.cpp:596`): mainnet's
coinbase transaction and merkle root, with the regtest time, bits and
nonce. -/
def regtestGenesis : Block where
  header :=
    { version := 1
      prevBlockHash := 0
      merkleRoot := mainnetGenesisMerkleRoot
      time := 1296688602
      bits := 0x207fffff
      nonce := 2 }
  txs := ⟨[Tx.legacy genesisCoinbaseBody (by simp [genesisCoinbaseBody])], by decide⟩

/-- The header of the regtest genesis block hashes to Core's asserted
`hashGenesisBlock`, `0f9188f13cb7b2…2206`. -/
theorem regtestGenesis_hash : regtestGenesis.header.hash = regtestGenesisHash := by
  decide +kernel

/-- The merkle root field of the regtest genesis block is the txid of its one
transaction. -/
theorem regtestGenesis_merkleRoot :
    regtestGenesis.header.merkleRoot = genesisCoinbaseBody.txid :=
  mainnetGenesis_merkleRoot

/-- Bitcoin Core v28.0's regtest parameters (`CRegTestParams`,
`kernel/chainparams.cpp:531-537, 596`). The BIP30 exception list and limit
are mainnet's, because Core's `IsBIP30Repeat` and
`BIP34_IMPLIES_BIP30_LIMIT` are the same on every network
(`validation.cpp:2533, 6304-6308`). -/
def regtest : ChainParams where
  genesis := regtestGenesis
  subsidyHalvingInterval := 150
  bip34Height := 1
  bip34Hash := 0
  bip30Repeats := mainnet.bip30Repeats
  bip34ImpliesBip30Limit := mainnet.bip34ImpliesBip30Limit
  scriptFlags := ScriptFlagParams.regtest

end ChainParams

namespace HeaderChainParams

/-- Bitcoin Core v28.0's regtest header chain parameters. -/
def regtest : HeaderChainParams := ofChainParams PowParams.regtest ChainParams.regtest

/-- The regtest genesis header hashes to Core's asserted
`hashGenesisBlock`. -/
theorem regtest_genesis_hash : regtest.genesis.hash = ChainParams.regtestGenesisHash :=
  ChainParams.regtestGenesis_hash

/-- The regtest genesis header satisfies the regtest proof-of-work rule: its
bits `0x207fffff` pass the range check and its hash is at most the
target. -/
theorem regtest_genesis_proofOfWork : regtest.pow.proofOfWorkRule.Holds regtest.genesis := by
  apply (regtest.pow.proofOfWorkRule.check_iff _).mp
  change PowParams.regtest.checkProofOfWork regtest.genesis.hash 0x207fffff = true
  rw [regtest_genesis_hash]
  decide +kernel

end HeaderChainParams

end BtcLean.Consensus
