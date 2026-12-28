import BtcLean.Impl.ISA.RV64.Chain.BtcdStep
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.Go.StateCall
import BtcLean.Impl.ISA.RV64.Chain.PeriodLibs
import BtcLean.Impl.ISA.RV64.Chain.PeriodRun

/-!
  # Tactics for btcd's loop over the periods

  * `period_open facts libs run` names the facts about a run of `thresholdState`.
  * `period_side` proves a fact about a register or about the memory at the end of a part.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open Lean (mkIdent)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The facts about the inputs, the frame and the ranges of a part of the run. -/
macro (name := periodOpenTactic) "period_open " facts:ident ppSpace libs:ident ppSpace run:ident :
    tactic => do
  let id := mkIdent
  let votes ← `(($libs).steps.libs.votes)
  `(tactic|
    (obtain ⟨$(id `now), $(id `pool), $(id `fresh), code, $(id `top), $(id `thread'), $(id `home),
       $(id `methods'), $(id `object), $(id `cell), $(id `wide), $(id `ask), $(id `free),
       $(id `list), $(id `far), $(id `room), $(id `picks), $(id `map), $(id `valid),
       $(id `voted)⟩ := $run
     obtain ⟨$(id `jumps), $(id `votes), $(id `header), $(id `index), $(id `work),
       $(id `time)⟩ := code
     have $(id `rt) := ($libs).steps.libs.rt
     have $(id `flag) := $(id `rt).flag
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     have $(id `guard) := ($(id `now)).world.guard
     have $(id `guard_in) := ($(id `now)).world.guard_in
     have $(id `thread) := ($facts).thread
     have $(id `link) := ($facts).link
     have $(id `frame) := ($facts).frame
     have $(id `spill) := ($facts).spill
     have $(id `away) := ($facts).away
     have $(id `away₁) := ($facts).away₁
     have $(id `away₂) := ($facts).away₂
     have $(id `lock) := ($facts).site.lock
     have $(id `shown) := ($(id `ask)).shown
     have $(id `cache) := ($facts).shown
     have $(id `cache') := ($facts).own
     have $(id `cached) := ($facts).map
     have $(id `slots) : Shown ($(id `G)).p.readable 8 (0x5ef650#64, 88) := ($votes).checker.shown
     have $(id `slots') : Within ($(id `S)).I (0x5ef650#64, 88) := ($votes).checker.constant.own
     have $(id `forced) : BtcLean.Impl.Btcd.RiscV.readLE ($(id `S)).start 0x5ef678#64 8 =
         0x2fdcd8#64 := ($votes).checker.constant.read 40 8 0x2fdcd8 (by decide)
     have $(id `started) : BtcLean.Impl.Btcd.RiscV.readLE ($(id `S)).start 0x5ef688#64 8 =
         0x2fdd68#64 := ($votes).checker.constant.read 56 8 0x2fdd68 (by decide)
     have $(id `asked) : BtcLean.Impl.Btcd.RiscV.readLE ($(id `S)).start 0x5ef698#64 8 =
         0x2fde00#64 := ($votes).checker.constant.read 72 8 0x2fde00 (by decide)))

/-- Prove a fact about a register or about the memory. -/
macro (name := periodSideTactic) "period_side" : tactic =>
  `(tactic| first
    | with_reducible assumption
    | (simp only [↓readPut]; done)
    | (simp only [↓readPut]; with_reducible assumption)
    | (simp only [↓readPut, readKnown]; done)
    | (simp only [↓readPut, readKnown, BitVec.ofNat_add]; done)
    | (simp only [readMemory]; done)
    | (simp only [readMemory]; with_reducible assumption)
    | region)

end BtcLean.Impl.ISA.RV64.Chain
