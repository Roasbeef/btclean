import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The database of a BlockChain

  The structure BlockChain has an interface value for the database. Its method `View` runs
  a closure that reads blocks. btcd can use any database, so the address of the method is a
  parameter.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The BlockChain at `b` has a database whose method `View` starts at `f`. -/
structure StoreSite (G : Program) (S : Given) (b f : Word) : Prop where
  /-- The interface value can be read. -/
  shown : Shown G.p.readable 8 (b + 32#64, 16)
  /-- No function changes it. -/
  own : Within S.I (b + 32#64, 16)
  /-- The table has the address of the method. -/
  shown' : Shown G.p.readable 8 (readLE S.start (b + 32#64) 8 + 56#64, 8)
  /-- No function changes it. -/
  own' : Within S.I (readLE S.start (b + 32#64) 8 + 56#64, 8)
  /-- The address. -/
  method : readLE S.start (readLE S.start (b + 32#64) 8 + 56#64) 8 = f
  /-- It is even. -/
  even : f.toNat % 2 = 0
  /-- The pointer to the parameters of the chain can be read. -/
  params : Shown G.p.readable 8 (b + 48#64, 8)
  /-- No function changes it. -/
  params' : Within S.I (b + 48#64, 8)
  /-- The pointer to the signet challenge can be read. -/
  challenge : Shown G.p.readable 8 (readLE S.start (b + 48#64) 8 + 80#64, 8)
  /-- No function changes it. -/
  challenge' : Within S.I (readLE S.start (b + 48#64) 8 + 80#64, 8)
  /-- The chain is not a signet: the challenge is nil. -/
  plain : readLE S.start (readLE S.start (b + 48#64) 8 + 80#64) 8 = 0#64

end BtcLean.Impl.ISA.RV64.Go
