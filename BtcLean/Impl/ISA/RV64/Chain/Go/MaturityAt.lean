import BtcLean.Consensus.Bip30
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The age of a spent coinbase in btcd's memory

  The parameters of the chain say that a coinbase can be spent after 100 blocks.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus

/-- The parameters at `a` say how old a coinbase must be. -/
structure MaturityAt (G : Program) (S : Given) (a : Word) : Prop where
  /-- The field can be read. -/
  shown : Shown G.p.readable 2 (a + 120#64, 2)
  /-- No function changes it. -/
  own : Within S.I (a + 120#64, 2)
  /-- The number of blocks. -/
  value : readLE S.start (a + 120#64) 2 = BitVec.ofNat 64 coinbaseMaturity

end BtcLean.Impl.ISA.RV64.Go
