import BtcLean.Impl.ISA.RV64.Chain.StepLibs
import BtcLean.Impl.ISA.RV64.Chain.StepRun

/-!
  # Tactics for btcd's thresholdStateTransition

  The function writes a line to the log for each new state. The arguments of the line are
  the old and the new state, which point into a table of small numbers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open Lean
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The facts for a log line and for the questions about the fork. -/
macro (name := stepFactsTactic) "step_facts" : tactic => do
  let id := mkIdent
  let votes ← `(($(id `libs)).votes)
  `(tactic|
    (have $(id `lock) := ($(id `site)).lock
     have $(id `shown) := ($(id `ask)).shown
     have $(id `slots) : Shown ($(id `G)).p.readable 8 (0x5ef650#64, 88) := ($votes).checker.shown
     have $(id `slots') : Within ($(id `S)).I (0x5ef650#64, 88) := ($votes).checker.constant.own
     have $(id `voted) : readLE ($(id `S)).start 0x5ef668#64 8 = 0x2fdbf8#64 :=
       ($votes).checker.constant.read 24 8 0x2fdbf8 (by decide)
     have $(id `eligible) : readLE ($(id `S)).start 0x5ef670#64 8 = 0x2fdc78#64 :=
       ($votes).checker.constant.read 32 8 0x2fdc78 (by decide)
     have $(id `ended) : readLE ($(id `S)).start 0x5ef680#64 8 = 0x2fdd20#64 :=
       ($votes).checker.constant.read 48 8 0x2fdd20 (by decide)
     have $(id `started) : readLE ($(id `S)).start 0x5ef688#64 8 = 0x2fdd68#64 :=
       ($votes).checker.constant.read 56 8 0x2fdd68 (by decide)
     have $(id `speedy) : readLE ($(id `S)).start 0x5ef690#64 8 = 0x2fddb0#64 :=
       ($votes).checker.constant.read 64 8 0x2fddb0 (by decide)
     have $(id `needed) : readLE ($(id `S)).start 0x5ef6a0#64 8 = 0x2f8410#64 :=
       ($votes).checker.constant.read 80 8 0x2f8410 (by decide)
     replace $(id `table) : $(id `r) 12 = 0x5ef650#64 := $(id `table)
     have $(id `type) : Within ($(id `S)).I (0x4bb400#64, 48) := ($(id `logs)).two.own
     have $(id `size) : readLE ($(id `S)).start 0x4bb400#64 8 = 32#64 :=
       ($(id `logs)).two.read 0 8 32 (by decide)
     have $(id `numbers) : Shown ($(id `G)).p.readable 8 (0x5f76a0#64, 2048) :=
       ($votes).numbers.shown
     have $(id `numbers') : Within ($(id `S)).I (0x5f76a0#64, 2048) := ($votes).numbers.constant.own
     have $(id `early) : Shown ($(id `G)).p.readable 8 (0x5e0830#64, 16) := ($votes).early.shown
     have $(id `early') : Within ($(id `S)).I (0x5e0830#64, 16) := ($votes).early.constant.own
     have $(id `one) : readLE ($(id `S)).start 0x5e0830#64 1 = 1#64 :=
       ($votes).early.constant.read 0 1 1 (by decide)
     have $(id `two) : readLE ($(id `S)).start 0x5e0838#64 1 = 2#64 :=
       ($votes).early.constant.read 8 1 2 (by decide)
     have $(id `active) : Shown ($(id `G)).p.readable 8 (0x5e08a8#64, 8) := ($votes).active.shown
     have $(id `active') : Within ($(id `S)).I (0x5e08a8#64, 8) := ($votes).active.constant.own
     have $(id `three) : readLE ($(id `S)).start 0x5e08a8#64 1 = 3#64 :=
       ($votes).active.constant.read 0 1 3 (by decide)
     have $(id `failed) : Shown ($(id `G)).p.readable 8 (0x5e0a38#64, 8) := ($votes).failed.shown
     have $(id `failed') : Within ($(id `S)).I (0x5e0a38#64, 8) := ($votes).failed.constant.own
     have $(id `four) : readLE ($(id `S)).start 0x5e0a38#64 1 = 4#64 :=
       ($votes).failed.constant.read 0 1 4 (by decide)
     have $(id `logShown) := ($(id `debug)).shown
     have $(id `logOwn) := ($(id `debug)).own
     have $(id `logShown') := ($(id `debug)).shown'
     have $(id `logOwn') := ($(id `debug)).own'
     have $(id `logTable) : readLE ($(id `S)).start 0xa87720#64 8 = $(id `t) := ($(id `debug)).table
     have $(id `logObject) : readLE ($(id `S)).start 0xa87728#64 8 = $(id `o) :=
       ($(id `debug)).object
     have $(id `logMethod) := ($(id `debug)).method))

/-- The facts about the frame and the ranges of a part of the run. -/
macro (name := stepRunTactic) "step_open " run:ident : tactic => do
  let id := mkIdent
  `(tactic|
    (obtain ⟨$(id `now), code, $(id `top), $(id `thread'), $(id `back), $(id `stored),
       $(id `methods'), $(id `object), $(id `ask), $(id `free)⟩ := $run
     obtain ⟨$(id `jumps), $(id `votes), $(id `header), $(id `index), $(id `work),
       $(id `time)⟩ := code
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     have $(id `guard) := ($(id `now)).world.guard
     have $(id `guard_in) := ($(id `now)).world.guard_in
     have $(id `thread) := ($(id `ready)).thread
     have $(id `link) := ($(id `ready)).link
     have $(id `away) := ($(id `ready)).frame (n := 96) (by omega)
     have $(id `frame) := ($(id `ready)).stack.owned (n := 96) (by omega) (by decide)
     simp only [subLiteral, List.cons_append, List.nil_append] at $(id `away):ident
     simp only [subLiteral] at $(id `frame):ident
     have separate := ($(id `ready)).separate
     simp only [Separate, List.cons_append, List.nil_append, List.append_nil, and_true]
       at separate
     obtain ⟨$(id `separate0), $(id `separate1)⟩ := separate))

/-- Run a log line about the change of the state. The numbers of the states are at `a` and
`b`. -/
macro (name := stepLogTactic) "step_log " a:term:max ppSpace b:term:max : tactic => do
  let id := mkIdent
  `(tactic|
    (go_run
     go_call ($(id `libs)).rt.newObject _ _ _ 32 8 with q heap ⟨fresh, obj, zeros⟩
     clear zeros
     go_run
     rw [even_target _ ($(id `debug)).even]
     go_hold (Within.part $(id `numbers') (by region : Part ($a, 1) _))
     go_hold (Within.part $(id `numbers') (by region : Part ($b, 1) _))
     go_call ($(id `debug)).call _ _ _ [($a, 1), ($b, 1)] 2 with q heap ⟨⟩
     · simp only [Nat.reduceMul]
       region
     · intro j lt
       interval_cases j
       all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd,
         readMemory, BitVec.add_zero]
       · exact .inl (.state (by region) (by region))
       · exact .inl (.state (by region) (by region))
     replace $(id `free) := free_same (m' := heap) $(id `free) (by region)))

/-- Show that a part of the run has reached its end. -/
macro (name := stepCloseTactic) "step_close" : tactic => do
  let id := mkIdent
  `(tactic|
    (refine ⟨by go_state, by constructor <;> assumption, ?_, ?_, ?_, ?_, ?_, ?_,
       ($(id `ask)).same (by region), free_same $(id `free) (by region)⟩
     all_goals first
       | with_reducible assumption
       | (simp only [↓readPut]; done)
       | (simp only [↓readPut]; assumption)
       | (simp only [readMemory]; done)
       | (simp only [readMemory]; assumption)))

end BtcLean.Impl.ISA.RV64.Chain
