import BtcLean.Impl.ISA.LoopPick
import BtcLean.Impl.ISA.RV64.LoopLeaf
import BtcLean.Impl.ISA.RV64.MethodEntry
import BtcLean.Impl.ISA.RV64.MethodNumber
import BtcLean.Impl.ISA.RV64.MethodRollRun
import BtcLean.Impl.ISA.RV64.RollIndexBlocks

/-!
  # OP_ROLL in btcd on RV64

  Checked claim: btcd's function for OP_ROLL does what the rule of the opcode
  says. It returns an error for an empty stack, for an operand that is not a
  number of at most four bytes, and for an index outside the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Method
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages

variable {j : Job} {lib : Library}

/-- btcd's OP_ROLL. -/
theorem roll_runs (deep : 328 ≤ j.need) (fee : 2 * j.H.charge 24 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdRV64OpRollBase, btcdRV64OpRoll) ∧
      Linked j.p v.I m (btcdRV64RollNBase, btcdRV64RollN))
    (needs : ∀ (v : Visit) m, j.extra v.I m →
      StackNeeds j.p lib j.H v.I m ∧ PopCode (ground j v m) lib) :
    Runs j lib btcdRV64OpRollBase opcodeArgs 122 := by
  refine StackRuns.runs (rule := pickRule true) ?_ (pick_rules _).2
  intro v s op e
  have g := e.given
  obtain ⟨text, roll⟩ := code v _ g.extra
  obtain ⟨needs, pop⟩ := needs v _ g.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have few := Nat.le_of_add_right_le o.few
  suffices Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 2) j.pl.vm j.pl.main j.pl.rows
      40 (2 * j.H.charge 24) s.mem (t.regs 10) t.mem (picked true items)) s by
    refine this.mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
    rw [e.stack] at out
    refine g.moved o.stack ?_ (fun ys => picked_mem) le_rfl fee out
    rw [o.bytes]
    exact picked_rule _ _ _
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := RollIndex.layout) (d := j.need - 32)
    o.enter (show 32 + (j.need - 32) ≤ j.need by omega) (by decide) o.owned o.holds
  rw [e.thread] at run b close
  refine .block (RollIndex.asks b.stage text run rfl e.args.2.2.2.2
    (by simpa using g.holds.engine.read.field 0 1 (by decide))) fun u ⟨m, k, at_, r10⟩ => ?_
  have b1 := b.turn k
  have same : ∀ x, v.I x → m x = s.mem x := fun x mine => k.frame.same x mine
  have charge : (ground j v s.mem).H.charge 24 = j.H.charge 24 := rfl
  have space (q : Memory) : (ground j v s.mem).H.room q = j.H.room q := rfl
  refine b1.popInt (G := ground j v s.mem) g.stage (fun x mem => item_kept (o.stack.2.2.2 x mem)
    fun x mine => ⟨mine, same x mine⟩) at_ pop (by decide) (by omega) r10 few
    (by rw [charge, space]; omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (by decide)
    (fun t x ys n eq number run value nil next => ?_) fun t bad run err next => ?_
  · subst eq
    have small := Handler.read_small number
    refine .block (RollIndex.passes next.stage text run value nil small) fun u ⟨at_, r10, r11⟩ => ?_
    have ⟨owned, holds⟩ := next.object at_ (d := j.need - 32) (top := 24) le_rfl (by decide)
    have grown := next.stage.effect.grown.room
    rw [space, space] at grown
    refine next.method at_ (n := 16) (by simp [Segwit.Avoid, Layout.top]) (by decide)
      (Roll.roll_run (at_.enter next.stage.kept.frame roll le_rfl (by decide) (by decide)) roll
        needs (by omega) r10 r11 owned holds (by rw [at_.mem, charge, space]; omega))
      (fun t zs eq run nil _ last => ?_) fun t eq run fault last => ?_
    · refine .block (RollIndex.ends (last.stage.forget (by simp)) text o.enter.even run)
        fun v ⟨run, same, r10⟩ => .done ?_
      have ⟨holds, stage⟩ := And.intro last.holds last.stage
      rw [← same] at holds stage
      have ⟨back, spent⟩ := close stage run
      refine ⟨back, spent.wider (fun _ mem => mem) (by omega), ?_⟩
      rw [picked_roll number, eq]
      exact ⟨r10.trans nil, holds⟩
    refine .block (RollIndex.ends (last.forget (by simp)) text o.enter.even run)
      fun v ⟨run, same, r10⟩ => .done ?_
    rw [← same] at last
    have ⟨back, spent⟩ := close last run
    refine ⟨back, spent.wider (fun _ mem => mem) (by omega), ?_⟩
    rw [picked_roll number, eq, r10]
    exact fault.ne_nil
  refine .block (RollIndex.fails (next.forget (by simp)) text o.enter.even run err)
    fun v ⟨run, same, r10⟩ => .done ?_
  rw [← same] at next
  have ⟨back, spent⟩ := close next run
  refine ⟨back, spent.wider (fun _ mem => mem) (by omega), ?_⟩
  rw [picked_bad bad, r10]
  exact err

end BtcLean.Impl.ISA.RV64.Loop
