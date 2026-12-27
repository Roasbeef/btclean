import BtcLean.Impl.ISA.LoopNewItem
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.SizeBlocks
import BtcLean.Impl.ISA.X86.StackEntry
import BtcLean.Impl.ISA.X86.StackFault
import BtcLean.Impl.ISA.X86.StackNumber

/-!
  # OP_SIZE in btcd on x86-64

  Checked claim: btcd's function for OP_SIZE does what the rule of the opcode
  says. It pushes the encoded length of the top item, or it returns an error for
  an empty stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages

variable {j : Job} {lib : Library} {d : Nat}

/-- btcd's OP_SIZE. -/
theorem size_runs (deep : 176 + d ≤ j.need)
    (fee : j.H.charge 24 ≤ j.fee ∧ j.H.charge 9 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdAMD64OpSizeBase, btcdAMD64OpSize))
    (needs : ∀ (v : Visit) m, j.extra v.I m →
      StackNeeds j.p lib j.H d v.I m ∧ PushCode j.p lib j.H d v.I m) :
    Handles j lib btcdAMD64OpSizeBase opcodeArgs 130 := by
  refine StackRuns.runs (rule := sizeRule) ?_ (size_rule _)
  intro v s op e
  have g := e.given
  have text := code v _ g.extra
  obtain ⟨needs, push⟩ := needs v _ g.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have few := o.few
  rw [op, show adds 130 = 1 by decide] at few
  have wide : j.pl.rows < 2 ^ 31 := g.holds.engine.short
  have user := push.user
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := Size.layout) (d := j.need - 48)
    o.enter (show 48 + (j.need - 48) ≤ j.need by omega) (by decide) o.owned o.holds
  cases items with
  | nil =>
    refine .block (Size.complains b text user (by omega) run e.args.2.2.2.2)
      fun u ⟨m, ptr, k, at_, r0, r3⟩ => ?_
    refine (b.stage.turn k).fault at_ needs (by omega) (by decide) r0 r3 (by decide) (by decide)
      (by omega) fun t run fault last => ?_
    refine .block (Size.refuses last text user o.enter.canonical run)
      fun w ⟨run, same, r0⟩ => .done ?_
    rw [← same] at last
    have ⟨back, spent⟩ := close last run
    rw [e.run.stack] at spent
    refine ⟨back, o.bytes ▸ g.answered ?_ le_rfl (by omega) spent.spent⟩
    rw [r0]
    exact (by decide : TokenizerImages.btcdAMD64ErrorITabBase ≠ 0)
  | cons x rest =>
    refine .block (Size.measures b text user (by omega) run e.args.2.2.2.2)
      fun u ⟨m, k, at_, r0, r3⟩ => ?_
    have short := (o.stack.2.2.2 x (.head _)).2.2.1
    refine (b.turn k).pushInt (n := x.bytes.length) at_ push (by omega) (by decide) r0
      (by rw [r3, BitVec.ofInt_natCast]) (by omega) (by simp at few ⊢; omega) (by omega)
      (by simp [Segwit.Avoid, Layout.top]) (by decide) fun t y run bytes new last => ?_
    refine .block (Size.ends last.stage text user o.enter.canonical run)
      fun w ⟨run, same, r0⟩ => .done ?_
    rw [← same] at last new
    have ⟨back, spent⟩ := close last.stage run
    rw [e.run.stack] at spent
    refine ⟨back, o.bytes ▸ g.renewed (rest := x :: rest) o.stack r0 ?_ (fun _ mem => mem) new
      last.holds le_rfl (by omega) spent.spent⟩
    rw [bytes]

end BtcLean.Impl.ISA.X86.Loop
