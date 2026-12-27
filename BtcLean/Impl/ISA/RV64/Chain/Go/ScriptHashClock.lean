import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # The global time of BIP16 in btcd on RV64

  btcd applies the rules of BIP16 to a block by its time. The variable `Bip16Activation` has the
  first time. It is a time of the package `time`: the word for the wall clock, which is zero here,
  and the seconds since the year 1.

  Checked claims:
  * `Extends.scriptHashClock`: more inputs keep the variable.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The first time at which the rules of BIP16 count, in seconds since 1970. -/
def scriptHashTime : Nat := 1333238400

/-- The global variable `Bip16Activation` has this time. -/
structure ScriptHashClock (G : Program) (S : Given) : Prop where
  /-- The variable can be read. -/
  shown : Shown G.p.readable 8 (0xa77dc0#64, 16)
  /-- No function changes it. -/
  own : Within S.I (0xa77dc0#64, 16)
  /-- There is no wall clock. -/
  wall : readLE S.start 0xa77dc0#64 8 = 0#64
  /-- The seconds since the year 1. -/
  seconds : readLE S.start 0xa77dc8#64 8 = 63468835200#64

variable {G : Program} {S S' : Given}

/-- More inputs keep the variable. -/
theorem Extends.scriptHashClock (e : Extends S S') (h : ScriptHashClock G S) :
    ScriptHashClock G S' where
  shown := h.shown
  own := e.within h.own
  wall := (e.read (h.own.part (by region))).trans h.wall
  seconds := (e.read (h.own.part (by region))).trans h.seconds

end BtcLean.Impl.ISA.RV64.Go
