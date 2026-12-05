import BtcLean.Consensus.ChainParams
import BtcLean.Consensus.Header.Version
import BtcLean.Consensus.Pow.CheckProofOfWork
/-!
  # Header chain parameters

  The rule for accepting a header onto a header chain reads three groups of
  consensus parameters: the proof-of-work parameters (`PowParams`: the limit,
  the target timespan and spacing, and the three network flags), the
  deployment heights of the version rule (`HeaderVersionParams`), and the
  genesis header, which Core loads from the chain parameters and never
  validates. `HeaderChainParams` holds the three together.

  The structure lives in its own module so that neither `ChainParams` nor the
  proof-of-work layer imports the other: `ChainParams` deliberately leaves the
  proof-of-work parameters out, and this module is the first place both are
  in scope.

  `HeaderVersionParams.ofChainParams` builds the version heights from a
  `ChainParams`: BIP34 from its `bip34Height` field, BIP66 and BIP65 from its
  script flag heights. `HeaderChainParams.ofChainParams` builds the whole
  structure from a `PowParams` and a `ChainParams`, taking the genesis header
  from the genesis block. `HeaderChainParams.mainnet` is
  `ofChainParams PowParams.mainnet ChainParams.mainnet`.

  Checked claims:

  * `HeaderVersionParams.ofChainParams_mainnet`: the version heights built
    from `ChainParams.mainnet` are `HeaderVersionParams.mainnet`.
  * `HeaderChainParams.mainnet_genesis_hash`: the mainnet genesis header
    hashes to Core's `hashGenesisBlock`.
  * `HeaderChainParams.mainnet_genesis_prevBlockHash`: the mainnet genesis
    header's previous-block hash is zero.
  * `HeaderChainParams.mainnet_genesis_proofOfWork`: the mainnet genesis
    header satisfies the mainnet proof-of-work rule. Core does not check it;
    the theorem is what lets the proof-of-work facts of a valid chain cover
    every header, genesis included.
-/

namespace BtcLean.Consensus

/-- The version heights a chain parameter set determines: BIP34 from its
`bip34Height`, BIP66 and BIP65 from its script flag heights. -/
def HeaderVersionParams.ofChainParams (params : ChainParams) : HeaderVersionParams where
  bip34Height := params.bip34Height
  bip66Height := params.scriptFlags.derSigHeight
  bip65Height := params.scriptFlags.checkLockTimeVerifyHeight

/-- The version heights built from the mainnet chain parameters are the
mainnet version heights. -/
theorem HeaderVersionParams.ofChainParams_mainnet :
    HeaderVersionParams.ofChainParams ChainParams.mainnet = HeaderVersionParams.mainnet := rfl

/-- The consensus parameters the header chain rule reads: the proof-of-work
parameters, the version deployment heights, and the genesis header. -/
structure HeaderChainParams where
  /-- The proof-of-work parameters (`powLimit`, timespan, spacing, flags). -/
  pow : PowParams
  /-- The deployment heights of the version rule. -/
  version : HeaderVersionParams
  /-- The genesis header, fixed by the chain parameters and never
  validated. -/
  genesis : BlockHeader

namespace HeaderChainParams

/-- The header chain parameters of a network given its proof-of-work
parameters and its chain parameters. -/
def ofChainParams (pow : PowParams) (params : ChainParams) : HeaderChainParams where
  pow := pow
  version := HeaderVersionParams.ofChainParams params
  genesis := params.genesis.header

/-- Bitcoin Core v28.0's mainnet header chain parameters. -/
def mainnet : HeaderChainParams := ofChainParams PowParams.mainnet ChainParams.mainnet

/-- The mainnet genesis header hashes to Core's asserted `hashGenesisBlock`,
`000000000019d6…e26f`. -/
theorem mainnet_genesis_hash : mainnet.genesis.hash = ChainParams.mainnetGenesisHash :=
  ChainParams.mainnetGenesis_hash

/-- The mainnet genesis header's previous-block hash is zero. -/
theorem mainnet_genesis_prevBlockHash : mainnet.genesis.prevBlockHash = 0 := rfl

/-- The mainnet genesis header satisfies the mainnet proof-of-work rule: its
bits `0x1d00ffff` pass the range check and its hash is at most the
target. -/
theorem mainnet_genesis_proofOfWork : mainnet.pow.proofOfWorkRule.Holds mainnet.genesis := by
  apply (mainnet.pow.proofOfWorkRule.check_iff _).mp
  change PowParams.mainnet.checkProofOfWork mainnet.genesis.hash 0x1d00ffff = true
  rw [mainnet_genesis_hash]
  decide +kernel

end HeaderChainParams

end BtcLean.Consensus
