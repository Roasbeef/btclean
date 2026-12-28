import BtcLean.Impl.ISA.RV64.Chain.Go.Clock

/-!
  # The clock of a BlockChain in btcd

  The structure BlockChain has the source of the time as an interface value.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The chain at `b` uses the clock at `c`. -/
structure ClockAt (G : Program) (S : Given) (b c : Word) (times : Nat → Prop) : Prop where
  /-- No function changes the interface value. -/
  own : Within S.I (b + 56#64, 16)
  /-- The table of its methods. -/
  table : readLE S.start (b + 56#64) 8 = 0x5ebc50#64
  /-- The object. -/
  object : readLE S.start (b + 64#64) 8 = c
  /-- The clock. -/
  clock : Clock G c times

end BtcLean.Impl.ISA.RV64.Go
