import BtcLean.Impl.ISA.LoopSize
import BtcLean.Impl.ISA.RV64.LoopLeaf
import BtcLean.Impl.ISA.RV64.MethodEntry
import BtcLean.Impl.ISA.RV64.MethodFault
import BtcLean.Impl.ISA.RV64.MethodNumber
import BtcLean.Impl.ISA.RV64.SizeBlocks

/-!
  # OP_SIZE in btcd on RV64

  Checked claim: btcd's function for OP_SIZE does what the rule of the opcode
  says. It pushes the encoded length of the top item, or it returns an error for
  an empty stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Handler (Answer ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Method
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages

variable {j : Job} {lib : Library}

/-- btcd's OP_SIZE. -/
theorem size_runs (deep : 168 ≤ j.need)
    (fee : j.H.charge 24 ≤ j.fee ∧ j.H.charge 9 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m → Linked j.p v.I m (btcdRV64OpSizeBase, btcdRV64OpSize))
    (needs : ∀ (v : Visit) m, j.extra v.I m →
      StackNeeds j.p lib j.H v.I m ∧ PushCode (ground j v m) lib) :
    Runs j lib btcdRV64OpSizeBase opcodeArgs 130 := by
  refine StackRuns.runs (rule := sizeRule) ?_ (size_rule _)
  intro v s op e
  have g := e.given
  have text := code v _ g.extra
  obtain ⟨needs, push⟩ := needs v _ g.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have few := o.few
  have one : adds v.op = 1 := by rw [op]; rfl
  have done {t : State} {cost : Nat} (back : Back s t) (le : cost ≤ j.fee)
      (spent : GoSpent j.H (s.regs 2) (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++
        [(s.regs 2 + 8, 40)]) cost s.mem t.mem)
      (h : Answer (ground j v s.mem) s.mem (sizeRule v.data.bytes (items.map Item.bytes))
        (t.regs 10) t.mem) : Back s t ∧
      StackAfter j v s.mem (sizeRule v.data.bytes v.st.stack) (t.regs 10) t.mem := by
    rw [o.bytes]
    rw [e.stack] at spent
    exact ⟨back, g.answered h le_rfl le spent⟩
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := Size.layout) (d := j.need - 48)
    o.enter (show 48 + (j.need - 48) ≤ j.need by omega) (by decide) o.owned o.holds
  rw [e.thread] at run b close
  have charge (n : Nat) : (ground j v s.mem).H.charge n = j.H.charge n := rfl
  have space (q : Memory) : (ground j v s.mem).H.room q = j.H.room q := rfl
  cases items with
  | nil =>
    refine .block (Size.complains b text run rfl e.args.2.2.2.2)
      fun u ⟨m, ptr, k, at_, r10, r11⟩ => ?_
    refine (b.stage.turn k).fault at_ needs.errors (by decide) r10 r11 (by decide) (by omega)
      fun t run fault last => ?_
    refine .block (Size.refuses last text o.enter.even run) fun v ⟨run, same, r10⟩ => .done ?_
    rw [← same] at last
    have ⟨back, spent⟩ := close last run
    refine done back (by omega) spent ?_
    rw [r10]
    exact (by decide : TokenizerImages.btcdRV64ErrorITabBase ≠ 0)
  | cons x rest =>
    refine .block (Size.measures b text run rfl e.args.2.2.2.2) fun u ⟨m, k, at_, r10, r11⟩ => ?_
    have same : ∀ x, v.I x → m x = s.mem x := fun x mine => k.frame.same x mine
    have short := (o.stack.2.2.2 x (.head _)).2.2.1
    refine (b.turn k).pushInt (G := ground j v s.mem) (n := x.bytes.length) g.stage
      (fun x mem => item_kept (o.stack.2.2.2 x mem) fun x mine => ⟨mine, same x mine⟩) at_ push
      (by decide) (by omega) r10 (by rw [r11, BitVec.ofInt_natCast]) (by omega)
      (by change _ < j.pl.rows; omega)
      (by rw [charge, space]; omega) (by simp [Segwit.Avoid, Layout.top]) (by decide) (by decide)
      fun t run pushed last => ?_
    refine .block (Size.ends last text o.enter.even run) fun v ⟨run, same, r10⟩ => .done ?_
    rw [← same] at last pushed
    have ⟨back, spent⟩ := close last run
    refine done back (by rw [charge]; omega) spent ?_
    rw [r10]
    exact pushed.answer

end BtcLean.Impl.ISA.RV64.Loop
