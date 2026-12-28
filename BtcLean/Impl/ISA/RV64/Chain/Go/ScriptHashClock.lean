import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # The global time of BIP16 in btcd on RV64

  btcd applies the rules of BIP16 to a block by its time. The variable `Bip16Activation` has the
  first time. It is a time of the package `time`: the word for the wall clock, which is zero here,
  and the seconds since the year 1.

  Checked claims:
  * `Extends.scriptHashClock`: more inputs keep the variable.
  * `clock_flag`: the code compares a time with the first time of BIP16.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus

/-- The first time at which the rules of BIP16 count, in seconds since 1970. -/
def scriptHashTime : Nat := 1333238400

/-- The rules of BIP16 count for the block. -/
abbrev ScriptHashOn (h : BlockHeader) : Prop := scriptHashTime ≤ h.time.toNat

/-- The global variable `Bip16Activation` has this time. -/
structure ScriptHashClock (G : Program) (S : Given) : Prop where
  /-- The variable can be read. -/
  shown : Shown G.p.readable 8 (0xa87fb0#64, 16)
  /-- No function changes it. -/
  own : Within S.I (0xa87fb0#64, 16)
  /-- There is no wall clock. -/
  wall : readLE S.start 0xa87fb0#64 8 = 0#64
  /-- The seconds since the year 1. -/
  seconds : readLE S.start 0xa87fb8#64 8 = 63468835200#64

variable {G : Program} {S S' : Given}

/-- More inputs keep the variable. -/
theorem Extends.scriptHashClock (e : Extends S S') (h : ScriptHashClock G S) :
    ScriptHashClock G S' where
  shown := h.shown
  own := e.within h.own
  wall := (e.read (h.own.part (by region))).trans h.wall
  seconds := (e.read (h.own.part (by region))).trans h.seconds

/-- The function stores whether the block comes before the first time of BIP16. -/
theorem clock_flag {time : Nat} (low : time < 2 ^ 32) {on : Prop} [Decidable on]
    (on_ : on ↔ scriptHashTime ≤ time) :
    (if (BitVec.ofNat 64 time).toInt < 1333238400 then 1#64 else 0#64) =
      if on then 0#64 else 1#64 := by
  rw [toInt_small (by omega)]
  rw [scriptHashTime] at on_
  by_cases yes : on
  · have := on_.mp yes
    rw [ite_eq_left yes, ite_eq_right (by omega)]
  · have := on_.not.mp yes
    rw [ite_eq_right yes, ite_eq_left (by omega)]

end BtcLean.Impl.ISA.RV64.Go
