import BtcLean.Consensus.ChainParams
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # Numbers of the chain parameters that btcd reads for a block on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Wide

/-- The chain parameters at `a` have these numbers. -/
structure RulesAt (G : Program) (S : Given) (a : Word) (P : ChainParams) : Prop where
  /-- The fields can be read. -/
  shown : Shown (reads G.p) 4 (a + 136#64, 16)
  /-- No function changes them. -/
  own : Within S.I (a + 136#64, 16)
  /-- `BIP0065Height`. -/
  bip65 : readLE S.start (a + 136#64) 4 =
    BitVec.ofNat 64 P.scriptFlags.checkLockTimeVerifyHeight
  /-- `BIP0066Height`. -/
  bip66 : readLE S.start (a + 140#64) 4 = BitVec.ofNat 64 P.scriptFlags.derSigHeight
  /-- The first height fits a signed number of 32 bits. -/
  low65 : P.scriptFlags.checkLockTimeVerifyHeight < 2 ^ 31
  /-- The second height does. -/
  low66 : P.scriptFlags.derSigHeight < 2 ^ 31

end BtcLean.Impl.ISA.X86.Go
