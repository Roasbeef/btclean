import BtcLean.Consensus.ChainParams
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The chain parameters that btcd's checkConnectBlock reads on RV64

  The function reads the heights of two soft forks and the number of blocks between two halvings
  of the subsidy.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The chain parameters at `a` have these numbers. -/
structure RulesAt (G : Program) (S : Given) (a : Word) (P : ChainParams) : Prop where
  /-- The fields can be read. -/
  shown : Shown G.p.readable 4 (a + 112#64, 16)
  /-- No function changes them. -/
  own : Within S.I (a + 112#64, 16)
  /-- `BIP0065Height`. -/
  bip65 : readLE S.start (a + 112#64) 4 =
    BitVec.ofNat 64 P.scriptFlags.checkLockTimeVerifyHeight
  /-- `BIP0066Height`. -/
  bip66 : readLE S.start (a + 116#64) 4 = BitVec.ofNat 64 P.scriptFlags.derSigHeight
  /-- `SubsidyReductionInterval`. -/
  interval : readLE S.start (a + 124#64) 4 = BitVec.ofNat 64 P.subsidyHalvingInterval
  /-- The first height fits a signed number of 32 bits. -/
  low65 : P.scriptFlags.checkLockTimeVerifyHeight < 2 ^ 31
  /-- The second height does. -/
  low66 : P.scriptFlags.derSigHeight < 2 ^ 31
  /-- The interval does. -/
  small : P.subsidyHalvingInterval < 2 ^ 31

end BtcLean.Impl.ISA.RV64.Go
