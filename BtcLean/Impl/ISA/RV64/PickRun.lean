import BtcLean.Impl.ISA.LoopPick
import BtcLean.Impl.ISA.RV64.LoopLeaf
import BtcLean.Impl.ISA.RV64.MethodEntry
import BtcLean.Impl.ISA.RV64.MethodFault
import BtcLean.Impl.ISA.RV64.MethodNumber
import BtcLean.Impl.ISA.RV64.MethodOutcome
import BtcLean.Impl.ISA.RV64.PickBlocks

/-!
  # OP_PICK in btcd on RV64

  Checked claim: btcd's function for OP_PICK does what the rule of the opcode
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

/-- btcd's OP_PICK. -/
theorem pick_runs (deep : 312 ≤ j.need) (fee : 2 * j.H.charge 24 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m → Linked j.p v.I m (btcdRV64OpPickBase, btcdRV64OpPick))
    (needs : ∀ (v : Visit) m, j.extra v.I m →
      StackNeeds j.p lib j.H v.I m ∧ PopCode (ground j v m) lib) :
    Runs j lib btcdRV64OpPickBase opcodeArgs 121 := by
  refine StackRuns.runs (rule := pickRule false) ?_ (pick_rules _).1
  intro v s op e
  have g := e.given
  have text := code v _ g.extra
  obtain ⟨needs, pop⟩ := needs v _ g.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have few := Nat.le_of_add_right_le o.few
  suffices Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 2) j.pl.vm j.pl.main j.pl.rows
      40 (2 * j.H.charge 24) s.mem (t.regs 10) t.mem (picked false items)) s by
    refine this.mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
    rw [e.stack] at out
    refine g.moved o.stack ?_ (fun ys => picked_mem) le_rfl fee out
    rw [o.bytes]
    exact picked_rule _ _ _
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := Pick.layout) (d := j.need - 128)
    o.enter (show 128 + (j.need - 128) ≤ j.need by omega) (by decide) o.owned o.holds
  rw [e.thread] at run b close
  refine .block (Pick.asks b.stage text run rfl e.args.2.2.2.2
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
    refine .block (Pick.finds next text run value nil small) fun u ⟨mem, way⟩ => ?_
    rw [← mem] at next
    rcases way with ⟨out, run⟩ | ⟨⟨low, high⟩, run, r6, r7, r10⟩
    · refine .block (Pick.complains (link := s.regs 1) (next.stage.forget (by simp)) text run)
        fun u ⟨m, ptr, k, at_, r10, r11⟩ => ?_
      refine ((next.stage.forget (l' := [(0, 8, s.regs 1)]) (by simp)).turn k).fault at_
        needs.errors
        (by decide) r10 r11 (by decide) (by rw [charge, space]; omega) fun t run fault last => ?_
      refine .block (Pick.refuses last text o.enter.even run) fun v ⟨run, same, r10, r11⟩ =>
        .done ?_
      rw [← same] at last
      have ⟨back, spent⟩ := close last run
      refine ⟨back, spent.wider (fun _ mem => mem) (by rw [charge]; omega), ?_⟩
      rw [picked_cons number, StackMoves.nip_none out, r10]
      exact (by decide : TokenizerImages.btcdRV64ErrorITabBase ≠ 0)
    obtain ⟨hi, x, lo, rfl, size, nip⟩ := StackMoves.nip_split low high
    have index : u.regs 10 = Tokenizer.word hi.length := by
      rw [r10, size, Tokenizer.word, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg low]
    refine .block (Pick.reads next text run r6 r7 index)
      fun u ⟨mem, run, r6, r8, ptr, len, cap, nil⟩ => ?_
    rw [← mem] at next
    refine .block (Pick.pushes next text needs.slices.quiet o.enter.even run r6 r8 ptr len cap nil
      (by rw [List.length_cons] at few; change _ ≤ j.pl.rows; omega)) fun v ⟨run, nil, last⟩ =>
      .done ?_
    have ⟨back, spent⟩ := close last.stage run
    refine ⟨back, spent.wider (fun _ mem => mem) (by rw [charge]; omega), ?_⟩
    rw [picked_cons number, nip]
    exact ⟨nil, last.holds⟩
  refine .block (Pick.fails (next.forget (by simp)) text o.enter.even run err)
    fun v ⟨run, same, r10⟩ => .done ?_
  rw [← same] at next
  have ⟨back, spent⟩ := close next run
  refine ⟨back, spent.wider (fun _ mem => mem) (by rw [charge]; omega), ?_⟩
  rw [picked_bad bad, r10]
  exact err

end BtcLean.Impl.ISA.RV64.Loop
