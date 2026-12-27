import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The database of a BlockChain on x86-64

  The structure BlockChain has an interface value for the database. Its method `View` runs
  a closure that reads blocks. btcd can use any database, so the address of the method is a
  parameter.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The BlockChain at `b` has a database whose method `View` starts at `f`. -/
structure StoreSite (G : Program) (S : Given) (b f : Word) : Prop where
  /-- The interface value can be read. -/
  shown : Shown (reads G.p) 8 (b + 32#64, 16)
  /-- No function changes it. -/
  own : Within S.I (b + 32#64, 16)
  /-- The table has the address of the method. -/
  shown' : Shown (reads G.p) 8 (readLE S.start (b + 32#64) 8 + 56#64, 8)
  /-- No function changes it. -/
  own' : Within S.I (readLE S.start (b + 32#64) 8 + 56#64, 8)
  /-- The address. -/
  method : readLE S.start (readLE S.start (b + 32#64) 8 + 56#64) 8 = f
  /-- It is canonical. -/
  low : Canonical f

end BtcLean.Impl.ISA.X86.Go
