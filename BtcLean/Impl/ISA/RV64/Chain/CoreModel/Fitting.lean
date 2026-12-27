import BtcLean.Consensus.HeaderChain.Params

/-!
  # Parameters of a network that fit the fields of Core

  Checked claims:
  * `mainnet_fitting`: those of the main network do.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Consensus

/-- The parameters fit the fields of the program. -/
structure Fitting (P : HeaderChainParams) : Prop where
  /-- The largest target has 256 bits. -/
  limit : P.pow.powLimit < 2 ^ 256
  /-- A block takes some time. -/
  positive : 0 < P.pow.targetSpacing
  /-- A period has a block. -/
  whole : P.pow.targetSpacing ≤ P.pow.targetTimespan
  /-- Four periods fit a signed number of 64 bits. -/
  short : P.pow.targetTimespan < 2 ^ 60
  /-- The heights fit signed numbers of 32 bits. -/
  bip34 : P.version.bip34Height < 2 ^ 31
  /-- The heights fit signed numbers of 32 bits. -/
  bip65 : P.version.bip65Height < 2 ^ 31
  /-- The heights fit signed numbers of 32 bits. -/
  bip66 : P.version.bip66Height < 2 ^ 31

/-- The main network. -/
theorem mainnet_fitting : Fitting .mainnet where
  limit := by decide
  positive := by decide
  whole := by decide
  short := by decide
  bip34 := by decide
  bip65 := by decide
  bip66 := by decide

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
