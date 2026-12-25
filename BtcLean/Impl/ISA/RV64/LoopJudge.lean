import BtcLean.Impl.ISA.RV64.LoopCounts
import BtcLean.Impl.ISA.RV64.LoopJudgeCode
import BtcLean.Impl.ISA.RV64.LoopLeaves
import BtcLean.Impl.ISA.RV64.LoopMiddle
import BtcLean.Impl.ISA.RV64.LoopPassed
import BtcLean.Impl.ISA.RV64.LoopTurnNeeds
import BtcLean.Impl.ISA.RV64.ScriptHashRedeem

/-!
  # Step checks the output script of a P2SH input on RV64

  At the end of the output script Step clears the altstack, counts the script
  and calls CheckErrorCondition.

  Checked claims:
  * Without a true item on the top of the stack the loop returns an error.
  * Else Step goes on, and the engine still holds the saved stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.ScriptHash (checkCall checking)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {r : Nat → Word}
  {link back q : Word} {items : List Item} {S : Scripts} {cost : Nat}

/-- Step returned the error of a callee, and the loop returns it. -/
theorem Middle.breaks (h : Middle j w (btcdRV64ExecuteLoopBase + word 40) link q items cost m heap)
    (N : TurnNeeds j lib S) {s u : State} (start : s.mem = m)
    (there : CheckedArrives j.p u (Stepping.Declined (w.a.sp - word 256)
      (btcdRV64ExecuteLoopBase + word 40) r heap)) (thread : r 27 = w.g) (bad : r 10 ≠ 0) :
    Served j.p lib (Broke j w link s) u := by
  refine Served.block there fun ⟨pc, r1, m1⟩ ⟨pc1, sp1, g1, _, res1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 res1 mem1
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1 mem1
  have wide : GoSpent j.H w.a.sp (stretchWords j w) cost m m1 := turn_spent (w := w) h.spent
  obtain ⟨same, frame⟩ := h.ready.stretch wide
  have loop := N.loop _ _ (j.steady _ _ _ m1 h.ready.extra fun x mem => ⟨mem, same x mem⟩)
  refine Served.block (Loop.breaks loop frame h.frames.area.2 h.hold
    (sp1.trans (BitVec.sub_add_cancel _ _)) (g1.trans thread) (by rw [res1]; exact bad))
    fun t ⟨pc3, sp3, g3, res, mem3⟩ => .done ⟨pc3, sp3, g3, res, cost, ?_⟩
  rw [mem3, start]
  exact wide

/-- Step counts the output script and calls CheckErrorCondition. -/
theorem judge_asks (h : Ready (j.under 256) w m) (top : 40 ≤ w.a.top)
    (code : StepCode j.p w.I m) (second : j.pl.index = 1)
    (marked : readLE m (j.pl.vm + 82) 1 = 1) (saved : Saved j.p w.I m j.pl.vm q items)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) m heap)
    (none : readLE heap (j.pl.vm + 328) 8 = 0) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (keeps : Keeps back j.pl.vm w.a.sp heap)
    (hold : Holding link j.pl.vm w.a.sp heap) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + word 292, r, heap⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64EngineStepBase + 422 ∧
        t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ t.regs 10 = j.pl.vm ∧ t.regs 11 = 0 ∧
        Middle j w back link q items (j.H.charge 24) m t.mem ∧
        (∀ x, Hits (j.pl.vm + 128, 24) x → t.mem x = m x) ∧
        ∃ its, w.st.stack = its.map Item.bytes ∧
          Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main 1003 its := by
  have h0 := (h.frames top code).after spent fun x mem q one => (h.advance_own q
    (alt_advance q one)).apart x mem
  obtain ⟨read, write, align⟩ := h0.spans
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨same, list, program⟩ : (∀ x, w.I x → heap x = m x) ∧
      (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := h.alt_kept spent
  have marked1 : readLE heap (j.pl.vm + 82) 1 = 1 :=
    (Taproot.read_kept same ((e.fixed (j.pl.vm, 128) (.head _)).field 82 1
      (show 82 + 1 ≤ 128 by decide))).trans
      marked
  have index : readLE heap (j.pl.vm + 152) 8 = 1 := by
    have := read_part list (e.read.field 128 40 (by decide)).1 (off := 24) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    refine this.trans ?_
    have old := e.index.1
    rw [second] at old
    exact old
  refine Stepping.arrives (checkCall h0.step.2.2 h0.step.1 (codeAway h0.engine.2.1 h0.step.1.2) read
    align h0.engine.1 h0.engine.2.1 h0.engine.2.2 stack keeps.2.2 index marked1)
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, arg2, arg3, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 arg2 arg3 mem2
  subst pc2
  obtain ⟨P, both, listed, stacked⟩ := h.counts top code spent none keeps hold mem2
  refine ⟨_, .refl, rfl, link2, sp2, g2.trans thread, arg2, arg3, ⟨P, ?_⟩, listed, stacked⟩
  refine saved.kept (fun x mem => ⟨mem, P.same x mem⟩) (h.copy_kept both fun r mem => ?_) e.read.1
  have fits := e.read.1
  simp only [altWords, countWords, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact field_apart fits 264 24 328 8 (by decide) (by decide)
  · exact (h.holds.clear (j.pl.vm + 176, 112) (.tail _ (.head _)) _
      (List.mem_of_getElem? (i := 6) rfl)).mono (.offsets (by simp))
  · exact field_apart fits 264 24 376 8 (by decide) (by decide)
  · exact field_apart fits 264 24 152 16 (by decide) (by decide)

/-- From the end of the output script to the return of CheckErrorCondition. -/
theorem judges (N : TurnNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib) (h : Ready (j.under 256) w m)
    (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (second : j.pl.index = 1 ∧ j.pl.count = 2)
    (marked : readLE m (j.pl.vm + 82) 1 = 1) (saved : Saved j.p w.I m j.pl.vm q items)
    (rich : j.H.charge 24 + j.H.charge 24 + j.H.charge 24 ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) {s : State} (start : s.mem = m) :
    Served j.p lib (fun t =>
      (¬TopTrue false w.st.stack ∧ Broke j w link s t) ∨
      (TopTrue false w.st.stack ∧ t.pc = btcdRV64EngineStepBase + 422 ∧
        t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ t.regs 10 = 0 ∧
        Middle j w (btcdRV64ExecuteLoopBase + word 40) link q items
          (j.H.charge 24 + (j.H.charge 24 + j.H.charge 24)) m t.mem ∧
        (∀ x, Hits (j.pl.vm + 128, 24) x → t.mem x = m x) ∧
        ∃ its : List Item, its.length ≤ 1000 ∧
          Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main 1003 its))
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have enough : j.H.charge 24 + j.H.charge 24 + j.H.charge 24 ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  have code := N.code _ _ h.extra
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  refine (clears (N.clear _ _ h.extra) h N.deep top closed (by omega) stack thread self keeps
    hold).bind fun ⟨pc1, r1, m1⟩ ⟨pc1, sp1, g1, keeps1, hold1, spent1, none1⟩ => ?_
  dsimp only at pc1 sp1 g1 keeps1 hold1 spent1 none1
  subst pc1
  refine Served.block (judge_asks h top code second.1 marked saved spent1 none1 sp1 g1 keeps1 hold1)
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, self2, last2, M, listed, its, eq, st⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 self2 last2 M listed st
  subst pc2
  have few : its.length ≤ 1000 := by
    have : w.st.stack.length + w.st.altStack.length ≤ 1000 := h.small
    rw [eq, List.length_map] at this
    omega
  have scripts : readLE m2 (j.pl.vm + 136) 8 = word 2 := by
    have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
    have := read_part listed (e.read.field 128 24 (by decide)).1 (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans (e.scripts.2.trans (congrArg word second.2))
  refine (M.toPassing.asks C (by have := N.deep; omega) N.base.2 scripts ⟨le_rfl, by decide⟩ st few
    (by
      have := M.spent.grown.room
      omega) link2 (by decide) sp2 g2 self2 last2).bind
    fun ⟨pc3, r3, m3⟩ ⟨pc3, sp3, g3, spent3, judged⟩ => ?_
  dsimp only at pc3 sp3 g3 spent3 judged
  subst pc3
  have M3 := M.called spent3 (fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .tail _ (.head _))
  rw [eq]
  have down : (w.a.sp - word 256).toNat % 8 = 0 := M3.frames.spans.2.2
  rcases judged with ⟨yes, zero, held⟩ | ⟨no, some⟩
  · refine .done (.inr ⟨yes, rfl, sp3, g3, zero, M3, fun x hit =>
      (M.head_kept .none spent3 (fun _ => id) x hit).trans (listed _ hit), its.tail, ?_, held⟩)
    rw [List.length_tail]
    omega
  · refine (M3.breaks N start (r := r3) (Stepping.unproven M3.frames.step.2.2 M3.frames.step.1 some
      sp3 M3.keeps.1 (slot_first 8 M3.frames.spans.1 down (by decide) (by decide)))
      g3 some).mono fun t broke => .inl ⟨no, broke⟩

end BtcLean.Impl.ISA.RV64.Loop
