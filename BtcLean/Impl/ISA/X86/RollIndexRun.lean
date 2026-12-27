import BtcLean.Impl.ISA.X86.LaxNumbers
import BtcLean.Impl.ISA.X86.RollIndexBlocks
import BtcLean.Impl.ISA.X86.RollRun
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # OP_ROLL in btcd on x86-64

  Checked claim: btcd's function for OP_ROLL does what the rule of the opcode
  says. It moves the item at the index on the top of the stack to the top, and
  it returns an error for an empty stack, for a wrong number and for an index
  outside the stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages

variable {j : Job} {lib : Library} {d : Nat}

/-- btcd's OP_ROLL. -/
theorem roll_runs (deep : 288 + d ≤ j.need ∧ 352 ≤ j.need) (fee : 2 * j.H.charge 24 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdAMD64OpRollBase, btcdAMD64OpRoll) ∧
      Linked j.p v.I m (btcdAMD64RollNBase, btcdAMD64RollN))
    (needs : ∀ (v : Visit) m, j.extra v.I m → PopCode j.p lib j.H d v.I m) :
    Handles j lib btcdAMD64OpRollBase opcodeArgs 122 := by
  refine StackRuns.runs (rule := pickRule true) ?_ (pick_rules _).2
  intro v s op e
  have g := e.given
  obtain ⟨text, roll⟩ := code v _ g.extra
  have pop := needs v _ g.extra
  have needs := pop.stack
  have user := needs.slices.user
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have few := o.few
  have wide : j.pl.rows < 2 ^ 31 := g.holds.engine.short
  suffices Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 4) j.pl.vm j.pl.main j.pl.rows
      40 (2 * j.H.charge 24) s.mem (t.regs 0) t.mem (picked true items)) s by
    refine this.mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
    rw [e.run.stack] at out
    refine g.moved o.stack ?_ (fun ys => picked_mem) le_rfl fee out
    rw [o.bytes]
    exact picked_rule _ _ _
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := RollIndex.layout) (d := j.need - 32)
    o.enter (show 32 + (j.need - 32) ≤ j.need by omega) (by decide) o.owned o.holds
  refine .block (RollIndex.asks b.stage text user (by omega) run e.args.2.2.2.2
    (by simpa using g.holds.engine.read.field 0 1 (by decide))) fun u ⟨m, k, at_, r0⟩ => ?_
  refine (b.turn k).popInt at_ pop (lax_numbers g) (fun x mem => o.stack.2.2.2 x mem) (by omega)
    (by decide) r0 (by omega) (by simp [Segwit.Avoid, Layout.top]) (by decide)
    (fun t x ys n eq number run value nil next => ?_) fun t bad run err next => ?_
  · subst eq
    have small := Handler.read_small number
    refine .block (RollIndex.passes next.stage text user (by omega) run value nil small)
      fun u ⟨at_, r0, r3⟩ => ?_
    have ⟨owned, holds⟩ := next.object at_ (d := j.need - 40) (top := 24) (by omega) (by decide)
    have hidden := (at_.hidden next.stage.kept.frame (by omega)).grown.room
    have grown := next.stage.effect.grown.room
    refine next.method at_ (by omega) (n := 16) (by simp [Segwit.Avoid, Layout.top]) (by decide)
      (Roll.roll_run (at_.enter next.stage.kept.frame roll (by omega) (by decide) (by decide)) roll
        needs (by omega) r0 r3 owned holds (by omega))
      (fun t zs eq run nil _ last => ?_) fun t eq run fault last => ?_
    · refine .block (RollIndex.ends (last.stage.forget (by simp)) text user o.enter.canonical run)
        fun v ⟨run, same, r0⟩ => .done ?_
      have ⟨holds, stage⟩ := And.intro last.holds last.stage
      rw [← same] at holds stage
      have ⟨back, spent⟩ := close stage run
      refine ⟨back, spent.spent.wider (fun _ mem => mem) (by omega), ?_⟩
      rw [picked_roll number, eq]
      exact ⟨r0.trans nil, holds⟩
    refine .block (RollIndex.ends (last.forget (by simp)) text user o.enter.canonical run)
      fun v ⟨run, same, r0⟩ => .done ?_
    rw [← same] at last
    have ⟨back, spent⟩ := close last run
    refine ⟨back, spent.spent.wider (fun _ mem => mem) (by omega), ?_⟩
    rw [picked_roll number, eq, r0]
    exact fault.ne_nil
  refine .block (RollIndex.fails (next.forget (by simp)) text user o.enter.canonical run err)
    fun v ⟨run, same, r0⟩ => .done ?_
  rw [← same] at next
  have ⟨back, spent⟩ := close next run
  refine ⟨back, spent.spent.wider (fun _ mem => mem) (by omega), ?_⟩
  rw [picked_bad bad, r0]
  exact err

end BtcLean.Impl.ISA.X86.Loop
