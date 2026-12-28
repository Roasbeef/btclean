import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The time from which btcd checks BIP16 on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The global variable `Bip16Activation` has this time. -/
structure ScriptHashClock (G : Program) (S : Given) : Prop where
  /-- The variable can be read. -/
  shown : Shown (reads G.p) 8 (0xfc7060#64, 16)
  /-- No function changes it. -/
  own : Within S.I (0xfc7060#64, 16)
  /-- There is no wall clock. -/
  wall : readLE S.start 0xfc7060#64 8 = 0#64
  /-- The seconds since the year 1. -/
  seconds : readLE S.start 0xfc7068#64 8 = 63468835200#64

end BtcLean.Impl.ISA.X86.Go
