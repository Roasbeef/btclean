import BtcLean.Consensus.Pow.Compact
/-!
  # Proof-of-work parameters

  `PowParams` carries the fields of Core's `Consensus::Params` that the
  proof-of-work functions read (`src/consensus/params.h:109-123`, v28.0):
  the proof-of-work limit, the target timespan and spacing, and the three
  flags `fPowAllowMinDifficultyBlocks`, `fPowNoRetargeting` and
  `enforce_BIP94`. The limit is a natural number here; Core stores it as a
  `uint256` and reads it with `UintToArith256`. The timespan and spacing are
  `int64_t` seconds in Core and positive on every network, so they are
  natural numbers here.

  `PowParams.mainnet` holds the values of `CMainParams`
  (`src/kernel/chainparams.cpp:99-104`): the limit
  `00000000ffff…ff` (`2 ^ 224 - 1`), a timespan of 14 days, a spacing of 600
  seconds, and all three flags clear. The difficulty adjustment interval is
  `nPowTargetTimespan / nPowTargetSpacing` (`DifficultyAdjustmentInterval`,
  `src/consensus/params.h:123`), 2016 blocks on mainnet.

  This structure has no definitions that depend on it beyond the interval
  and the compact encoding of the limit; the rules that read it live in the
  modules beside it.

  Checked claims:

  * `PowParams.mainnet_interval`: the mainnet difficulty adjustment interval
    is 2016 blocks.
  * `PowParams.mainnet_powLimitCompact`: the compact encoding of the mainnet
    limit is `0x1d00ffff`.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- The consensus parameters Core's proof-of-work functions read. -/
structure PowParams where
  /-- The largest target a header may claim (`powLimit`). -/
  powLimit : Nat
  /-- The intended duration of one difficulty period, in seconds
  (`nPowTargetTimespan`). -/
  targetTimespan : Nat
  /-- The intended time between blocks, in seconds (`nPowTargetSpacing`). -/
  targetSpacing : Nat
  /-- Whether a block more than twice the spacing after its parent may use the
  limit (`fPowAllowMinDifficultyBlocks`, test networks). -/
  allowMinDifficultyBlocks : Bool
  /-- Whether the target never changes (`fPowNoRetargeting`, regtest). -/
  noRetargeting : Bool
  /-- Whether a retarget starts from the first block of the period rather than
  the last (`enforce_BIP94`, testnet4 and regtest). -/
  enforceBip94 : Bool

namespace PowParams

/-- The number of blocks in a difficulty period
(`DifficultyAdjustmentInterval`): the timespan divided by the spacing. -/
def interval (p : PowParams) : Nat := p.targetTimespan / p.targetSpacing

/-- The compact encoding of the limit (`UintToArith256(powLimit).GetCompact()`). -/
def powLimitCompact (p : PowParams) : UInt32 := getCompact p.powLimit

/-- Bitcoin Core v28.0's mainnet values (`CMainParams`,
`kernel/chainparams.cpp:99-104`). -/
def mainnet : PowParams where
  powLimit := 2 ^ 224 - 1
  targetTimespan := 14 * 24 * 60 * 60
  targetSpacing := 10 * 60
  allowMinDifficultyBlocks := false
  noRetargeting := false
  enforceBip94 := false

/-- The mainnet difficulty adjustment interval is 2016 blocks. -/
theorem mainnet_interval : mainnet.interval = 2016 := rfl

/-- The compact encoding of the mainnet limit is `0x1d00ffff`. -/
theorem mainnet_powLimitCompact : mainnet.powLimitCompact = 0x1d00ffff := by
  have hb : byteLength (2 ^ 224 - 1) = 28 :=
    byteLength_eq (by norm_num) (by norm_num) (by norm_num)
  have hr : rawMantissa (2 ^ 224 - 1) = 2 ^ 24 - 1 := by
    rw [rawMantissa_of_three_le (by rw [hb]; norm_num), hb]
    norm_num
  simp only [powLimitCompact, mainnet, getCompact, encodedSize, encodedMantissa, hr, hb]
  rfl

end PowParams

end BtcLean.Consensus
