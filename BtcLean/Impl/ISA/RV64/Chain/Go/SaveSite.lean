import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The method that writes to the database of a BlockChain

  The structure BlockChain has an interface value for the database. Its method `Update` runs
  a closure that saves blocks. btcd can use any database, so the address of the method is a
  parameter.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The BlockChain at `b` has a database whose method `Update` starts at `f`. -/
structure SaveSite (G : Program) (S : Given) (b f : Word) : Prop where
  /-- The interface value can be read. -/
  shown : Shown G.p.readable 8 (b + 32#64, 16)
  /-- No function changes it. -/
  own : Within S.I (b + 32#64, 16)
  /-- The table has the address of the method. -/
  shown' : Shown G.p.readable 8 (readLE S.start (b + 32#64) 8 + 48#64, 8)
  /-- No function changes it. -/
  own' : Within S.I (readLE S.start (b + 32#64) 8 + 48#64, 8)
  /-- The address. -/
  method : readLE S.start (readLE S.start (b + 32#64) 8 + 48#64) 8 = f
  /-- It is even. -/
  even : f.toNat % 2 = 0

end BtcLean.Impl.ISA.RV64.Go
