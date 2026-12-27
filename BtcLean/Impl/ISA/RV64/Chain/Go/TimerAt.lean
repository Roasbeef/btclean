import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # The start and the end of a vote in btcd's memory

  The structures MedianTimeDeploymentStarter and MedianTimeDeploymentEnder have the same
  two fields: a clock and a time. The clock is the block chain itself, which knows the
  median time of the blocks. The zero time stands for a vote without a start or without
  an end.

  Checked claims:
  * `Extends.timer`: more inputs keep the clock and the time.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The object at `a` asks the chain at `b` for the time and has the time `t`. -/
structure TimerAt (G : Program) (S : Given) (a b : Word) (t : Option Nat) : Prop where
  /-- The object can be read. -/
  shown : Shown G.p.readable 8 (a, 40)
  /-- No function changes it. -/
  own : Within S.I (a, 40)
  /-- The methods of the clock. -/
  table : readLE S.start a 8 = BlockImages.btcdRV64ClockTableBase
  /-- The clock is the chain. -/
  clock : readLE S.start (a + 8#64) 8 = b
  /-- The time has no nanoseconds. -/
  nanos : readLE S.start (a + 16#64) 8 = 0#64
  /-- The seconds of the time. -/
  time : readLE S.start (a + 24#64) 8 = t.elim 0#64 fun n => BitVec.ofNat 64 (n + epoch)
  /-- The time is not too large. -/
  small : ∀ n ∈ t, n < 2 ^ 61

variable {G : Program} {S S' : Given} {a b : Word} {t : Option Nat}

/-- An input with a clock and a time. -/
theorem Extends.timer (e : Extends S S') (h : TimerAt G S a b t) : TimerAt G S' a b t where
  shown := h.shown
  own := e.within h.own
  table := (e.read (h.own.part (by region))).trans h.table
  clock := (e.read (h.own.part (by region))).trans h.clock
  nanos := (e.read (h.own.part (by region))).trans h.nanos
  time := (e.read (h.own.part (by region))).trans h.time
  small := h.small

end BtcLean.Impl.ISA.RV64.Go
