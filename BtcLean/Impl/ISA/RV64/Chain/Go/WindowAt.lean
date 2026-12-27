import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The numbers of a vote in the parameters of btcd's network

  The structure BlockChain points to the structure chaincfg.Params. There are the number
  of votes that a soft fork needs and the number of blocks in a period.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The chain at `b` belongs to a network whose periods have `period` blocks. A soft fork
needs `threshold` votes. -/
structure WindowAt (G : Program) (S : Given) (b : Word) (period threshold : Nat) : Prop where
  /-- The chain points to the parameters. -/
  shown : Shown G.p.readable 8 (b + 48#64, 8)
  /-- No function changes the pointer. -/
  own : Within S.I (b + 48#64, 8)
  /-- The parameters can be read. -/
  shown' : Shown G.p.readable 8 (readLE S.start (b + 48#64) 8 + 200#64, 8)
  /-- No function changes them. -/
  own' : Within S.I (readLE S.start (b + 48#64) 8 + 200#64, 8)
  /-- The number of votes. -/
  votes : readLE S.start (readLE S.start (b + 48#64) 8 + 200#64) 4 = BitVec.ofNat 64 threshold
  /-- The length of a period. -/
  blocks : readLE S.start (readLE S.start (b + 48#64) 8 + 204#64) 4 = BitVec.ofNat 64 period
  /-- A period has a block. -/
  some : 0 < period
  /-- The numbers are small. -/
  small : period < 2 ^ 31 ∧ threshold < 2 ^ 32

end BtcLean.Impl.ISA.RV64.Go
