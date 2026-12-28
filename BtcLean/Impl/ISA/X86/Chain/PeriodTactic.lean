import BtcLean.Impl.ISA.X86.Chain.PeriodRun

/-!
  # Tactics for btcd's loop over the periods on x86-64

  * `xperiod_open facts libs run` names the facts about a run of `thresholdState`.
  * `xperiod_side` proves a fact about a register or about the memory at the end of a part.

  Checked claims: none. This module defines tactics.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open Lean (mkIdent)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The facts about the inputs, the frame and the ranges of a part of the run. -/
macro (name := xperiodOpenTactic) "xperiod_open " facts:ident ppSpace libs:ident ppSpace
    run:ident : tactic => do
  let id := mkIdent
  let votes ← `(($libs).libs.votes)
  `(tactic|
    (obtain ⟨$(id `now), $(id `pool), $(id `fresh), code, mid, $(id `methods'), $(id `object),
       $(id `cell), $(id `wide), $(id `ask), $(id `free), $(id `list), $(id `far), $(id `room),
       $(id `picks), $(id `map), $(id `valid), $(id `voted)⟩ := $run
     obtain ⟨$(id `top_now), $(id `base_now), $(id `thread_now), $(id `low_now),
       $(id `high_now), $(id `forward_now), $(id `ret), $(id `saved)⟩ := mid
     obtain ⟨$(id `jumps), $(id `header), $(id `index), $(id `work), $(id `time)⟩ := code
     have $(id `rt) := ($libs).libs.rt
     have $(id `flag) := $(id `rt).flag
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     have $(id `guard) := ($(id `now)).world.guard
     have $(id `guard_in) := ($(id `now)).world.guard_in
     have $(id `thread) := ($facts).thread
     have $(id `home) := ($facts).home
     have $(id `link) := ($facts).link
     have $(id `below) := ($facts).below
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
     have $(id `slots) : Shown (reads ($(id `G)).p) 8
         (BtcLean.Impl.ISA.BlockImages.btcdAMD64CheckerTableBase, 88) := ($votes).checker.shown
     have $(id `slots') : Within ($(id `S)).I
         (BtcLean.Impl.ISA.BlockImages.btcdAMD64CheckerTableBase, 88) :=
       ($votes).checker.constant.own
     have $(id `forced) : BtcLean.Impl.Btcd.RiscV.readLE ($(id `S)).start 0xb08158#64 8 =
         0x7c7560#64 := ($votes).checker.constant.read 40 8 0x7c7560 (by decide)
     have $(id `started) : BtcLean.Impl.Btcd.RiscV.readLE ($(id `S)).start 0xb08168#64 8 =
         0x7c7620#64 := ($votes).checker.constant.read 56 8 0x7c7620 (by decide)
     have $(id `asked) : BtcLean.Impl.Btcd.RiscV.readLE ($(id `S)).start 0xb08178#64 8 =
         0x7c76c0#64 := ($votes).checker.constant.read 72 8 0x7c76c0 (by decide)))

/-- Prove a fact about a register or about the memory. -/
macro (name := xperiodSideTactic) "xperiod_side" : tactic =>
  `(tactic| first
    | with_reducible assumption
    | (simp only [↓readPut]; done)
    | (simp only [↓readPut]; with_reducible assumption)
    | (simp only [↓readPut, readKnown]; done)
    | (simp only [↓readPut, readKnown, BitVec.ofNat_add]; done)
    | (simp only [readMemory]; done)
    | (simp only [readMemory]; with_reducible assumption)
    | region)

end BtcLean.Impl.ISA.X86.Chain
