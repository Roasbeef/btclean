import BtcLean.Consensus.Header.Version
import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The heights of the version rule in btcd

  The structure chaincfg.Params has the heights from which on a block needs a
  higher version.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Consensus

/-- The parameters of a network at `a` have the heights `v`. -/
structure VersionsAt (S : Given) (a : Word) (v : HeaderVersionParams) : Prop where
  /-- From here on the version is at least 2. -/
  two : readLE S.start (a + 120#64) 4 = BitVec.ofNat 64 v.bip34Height
  /-- From here on it is at least 3. -/
  three : readLE S.start (a + 140#64) 4 = BitVec.ofNat 64 v.bip66Height
  /-- From here on it is at least 4. -/
  four : readLE S.start (a + 136#64) 4 = BitVec.ofNat 64 v.bip65Height
  /-- The heights are positive 32-bit integers. -/
  small : v.bip34Height < 2 ^ 31 ∧ v.bip66Height < 2 ^ 31 ∧ v.bip65Height < 2 ^ 31

end BtcLean.Impl.ISA.RV64.Go
