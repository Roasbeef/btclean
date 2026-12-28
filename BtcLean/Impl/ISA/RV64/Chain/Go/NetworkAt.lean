import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt

/-!
  # The network of a block chain in btcd

  The structure BlockChain points to the parameters of its network. It also has
  the limits of the duration of a period and the number of blocks in a period.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus

/-- The address of the methods of a BlockChain for the interface ChainCtx. -/
abbrev chainTable : Word := 0x5ee548#64

/-- The BlockChain at `a` belongs to a network with the parameters `p`. -/
structure NetworkAt (G : Program) (S : Given) (a : Word) (p : PowParams) : Prop where
  /-- The object can be read. -/
  shown : Shown G.p.readable 8 (a, 128)
  /-- No function changes the pointer to the parameters. -/
  field : Within S.I (a + 48#64, 8)
  /-- No function changes the numbers. -/
  own : Within S.I (a + 104#64, 20)
  /-- The parameters. -/
  params : ParamsAt G S (readLE S.start (a + 48#64) 8) p
  /-- The least duration of a period. -/
  least : readLE S.start (a + 104#64) 8 = BitVec.ofNat 64 (p.targetTimespan / 4)
  /-- The largest one. -/
  most : readLE S.start (a + 112#64) 8 = BitVec.ofNat 64 (p.targetTimespan * 4)
  /-- The number of blocks in a period. -/
  interval : readLE S.start (a + 120#64) 4 = BitVec.ofNat 64 p.interval
  /-- A period has blocks. -/
  some : 0 < p.interval
  /-- It has fewer than 2^31 blocks. -/
  few : p.interval < 2 ^ 31

end BtcLean.Impl.ISA.RV64.Go
