import BtcLean.Impl.ISA.RV64.LoopJudgeCode
import BtcLean.Impl.ISA.RV64.LoopLeaves
import BtcLean.Impl.ISA.RV64.LoopMiddle
import BtcLean.Impl.ISA.RV64.LoopSave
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
  have own : ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 m :=
    fun q mem => h.advance_own q mem
  have own' : ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 heap :=
    fun q mem => (own q mem).after spent.grown
  have sub : ∀ q ∈ altWords j.pl, q ∈ advanceWords j.pl := fun q mem => by
    simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]
  have h0 := (h.frames top code).after spent fun x mem q one => (own q (sub q one)).apart x mem
  obtain ⟨read, write, align⟩ := h0.spans
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨same, list, program⟩ : (∀ x, w.I x → heap x = m x) ∧
      (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := h.alt_kept spent
  have wide : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m heap :=
    spent.wider sub le_rfl
  have fixed (off k : Nat) (fits : off + k ≤ 128) :
      readLE heap (j.pl.vm + word off) k = readLE m (j.pl.vm + word off) k :=
    Taproot.read_kept same ((e.fixed (j.pl.vm, 128) (.head _)).field off k fits)
  have index : readLE heap (j.pl.vm + 152) 8 = 1 := by
    have := read_part list (e.read.field 128 40 (by decide)).1 (off := 24) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    refine this.trans ?_
    have old := e.index.1
    rw [second] at old
    exact old
  refine Stepping.arrives (checkCall h0.step.2.2 h0.step.1 (codeAway h0.engine.2.1 h0.step.1.2) read
    align h0.engine.1 h0.engine.2.1 h0.engine.2.2 stack keeps.2.2 index
    ((fixed 82 1 (by decide)).trans marked)) fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, arg2, arg3,
      mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 arg2 arg3 mem2
  subst pc2
  have writes2 : Changes (countWords j.pl.vm) heap m2 := by
    rw [mem2]
    refine .trans (.trans (.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
      (.store (base := j.pl.vm + 152) (size := 16) (off := 8) (.tail _ (.head _)) (by decide) ?_ _
        _)) (.store (base := j.pl.vm + 152) (size := 16) (off := 0) (.tail _ (.head _)) (by decide)
        (BitVec.add_zero _).symm _ _)
    rw [BitVec.add_assoc]
    rfl
  have mine (q : Word × Nat) (mem : q ∈ countWords j.pl.vm) :
      q ∈ advanceWords j.pl := by
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]
  have spent2 : GoSpent j.H w.a.sp (countWords j.pl.vm) 0 heap m2 :=
    .changed (k := 136) (n := 88) h0.frame (writes2.mono fun q mem => .tail _ mem)
      (by have := h0.area.1; omega) (by decide) fun x at_ q one => owned_free (own' q (mine q one))
        at_
  have h2 := h0.after spent2 fun x mem q one => (own' q (mine q one)).apart x mem
  obtain ⟨keeps2, hold2⟩ := h0.words (writes2.mono fun q mem => .tail _ mem) (fun q mem => by
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨376, rfl, show 376 + 8 ≤ 440 by decide⟩
    · exact ⟨152, rfl, show 152 + 16 ≤ 440 by decide⟩) keeps hold
  have total : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m m2 :=
    wide.trans (spent2.wider mine le_rfl)
  have same2 : ∀ x, w.I x → m2 x = m x := (h.stretch (turn_spent (advance_turn total))).1
  refine ⟨_, .refl, rfl, link2, sp2, g2.trans thread, arg2, arg3, ⟨h, h2, keeps2, hold2,
    advance_turn total, ?_, ⟨?_, ?_⟩, ?_⟩, (h.advance_kept total).2,
    (h.advance_kept total).1⟩
  · rw [mem2]
    exact Scan.read_eight _ _ _
  · refine (writes2.read fun r mem => ?_).trans none
    simp only [countWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fields_apart j.pl.vm (i := 328) (n := 8) (j := 376) (k := 8) (by decide) (by decide)
    · exact fields_apart j.pl.vm (i := 328) (n := 8) (j := 152) (k := 16) (by decide) (by decide)
  · rw [mem2]
    simp (disch := decide) only [checking, Execute.resetCounters, DisjointRead.read_field,
      Scan.read_eight, BitVec.ofNat_eq_ofNat]
  · have both : GoSpent j.H w.a.sp (altWords j.pl ++ countWords j.pl.vm) (j.H.charge 24) m m2 :=
      (spent.wider (fun q mem => List.mem_append_left _ mem) le_rfl).trans
        (spent2.wider (fun q mem => List.mem_append_right _ mem) le_rfl)
    refine saved.kept (fun x mem => ⟨mem, same2 x mem⟩) (h.copy_kept both fun r mem => ?_) e.read.1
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
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have few : its.length ≤ 1000 := by
    have : w.st.stack.length + w.st.altStack.length ≤ 1000 := h.small
    rw [eq, List.length_map] at this
    omega
  obtain ⟨same, frame⟩ := h.stretch (turn_spent (w := w) M.spent)
  have extra := j.steady _ _ _ m2 h.extra fun x mem => ⟨mem, same x mem⟩
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have old : Handler.Stage (ground j v m) v.a m := h.holds.stage h.frame
  have stage : Handler.Stage (ground j v m2) v.a m2 := old.rebase frame same M.spent.grown
  have calls : Calls (ground j v m2) (w.a.depth - 256) btcdRV64CheckErrorConditionBase
      ⟨btcdRV64CheckErrorConditionBase, r2, m2⟩ := by
    refine ⟨rfl, by dsimp only; rw [link2]; decide, g2, ?_⟩
    dsimp only
    rw [sp2]
    exact stage.callee (k := 256) (d := w.a.depth - 256) (top := 48)
      (by change _ ≤ w.a.depth; omega) (by omega) rfl
  have still := (h.holds.still (j.pl.vm + 128, 40) (.head _)).after M.spent.grown
  refine checkErrorCondition (clean := false) (C v m2 extra) calls
    (by have := N.deep; omega) st few self2 (fun heap one => ?_)
    (by
      have := M.spent.grown.room
      change j.H.charge 24 + j.H.charge 24 ≤ j.H.room m2
      omega)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3⟩ spent3 judged => ?_
  · dsimp only at one last2 ⊢
    rw [sp2] at one
    rw [last2]
    have up : GoSpent j.H w.a.sp [] 0 m2 heap :=
      spent_up M.frames.frame (by decide) M.frames.area.1 (one.wider nofun le_rfl)
    have kept : ∀ x, w.I x → heap x = m2 x := fun x mem => up.kept x (frame.safe x mem) nofun
    have fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := by
      intro x hit
      refine Eq.trans ?_ ((h.turn_kept M.spent).2 x hit)
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact up.kept _ (((h.holds.still (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _)))).after
        M.spent.grown).safe.2 i lt) nofun
    have flags : readLE heap j.pl.vm 4 = readLE m j.pl.vm 4 :=
      read_first (n := 128) (fun x hit => by
        obtain ⟨o, lt, rfl⟩ := hit.offset
        have mem := (e.fixed (j.pl.vm, 128) (.head _)).2 o lt
        exact (kept _ mem).trans (same _ mem)) (by have := e.read.1; omega) (by decide)
    have tap := read_part fields (e.read.field 384 48 (by decide)).1 (off := 40) (k := 8)
      (by decide)
    rw [BitVec.add_assoc] at tap
    refine ⟨⟨.inl rfl, ?_, tap.trans (e.tap.trans N.base.2), .inl rfl⟩, 2, 2, ?_, ?_, by decide,
      le_rfl⟩
    · change readLE heap j.pl.vm 4 &&& 32 = 0
      rw [flags, e.flags]
      cases j.ctx.flags
      decide +revert +kernel
    · have := up.read (still.safe.field 24 8 (show 24 + 8 ≤ 40 by decide)) fun _ => nofun
      dsimp only at this
      rw [BitVec.add_assoc] at this
      exact this.trans M.index
    · have := up.read (still.safe.field 8 8 (show 8 + 8 ≤ 40 by decide)) fun _ => nofun
      dsimp only at this
      rw [BitVec.add_assoc] at this
      have same := read_part listed (e.read.field 128 24 (by decide)).1 (off := 8) (k := 8)
        (by decide)
      rw [BitVec.add_assoc] at same
      exact this.trans (same.trans (e.scripts.2.trans (congrArg word second.2)))
  dsimp only at pc3 sp3 g3 spent3 judged
  rw [link2] at pc3
  subst pc3
  rw [sp2] at spent3
  have M3 := M.called (rs := [(j.pl.vm + 296, 8)]) (spent3.wider
    (fun q mem => List.mem_cons_of_mem _ mem) le_rfl) (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .tail _ (.head _))
  rw [eq, ← passes_iff]
  have down : (w.a.sp - word 256).toNat % 8 = 0 := M3.frames.spans.2.2
  rcases judged with ⟨yes, zero, _, held⟩ | ⟨no, some⟩
  · refine .done (.inr ⟨yes, rfl, sp3.trans sp2, g3.trans g2, zero, M3, fun x hit => ?_,
      its.tail, ?_, held⟩)
    · obtain ⟨o, lt, rfl⟩ := hit.offset
      refine Eq.trans ?_ (listed _ hit)
      have own := (h.late_own _ (.head _)).after M.spent.grown
      refine (spent_up M.frames.frame (by decide) M.frames.area.1 (spent3.wider
        (fun q mem => List.mem_cons_of_mem _ mem) le_rfl)).kept _ (own.safe.2 o lt) fun r one => ?_
      obtain rfl := List.mem_singleton.mp one
      by_contra! inside
      exact field_apart e.read.1 128 24 296 8 (by decide) (by decide) _ hit inside
    rw [List.length_tail]
    omega
  · refine (M3.breaks N start (r := r3) (Stepping.unproven M3.frames.step.2.2 M3.frames.step.1 some
      (sp3.trans sp2) M3.keeps.1 (slot_first 8 M3.frames.spans.1 down (by decide) (by decide)))
      (g3.trans g2) some).mono fun t broke => .inl ⟨no, broke⟩

end BtcLean.Impl.ISA.RV64.Loop
