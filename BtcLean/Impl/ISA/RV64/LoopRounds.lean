import BtcLean.Impl.ISA.LoopStretch
import BtcLean.Impl.ISA.RV64.LoopRoundsCode
import BtcLean.Impl.ISA.RV64.LoopStep
import BtcLean.Script.Interpreter.RunStep

/-!
  # All opcodes of one script in btcd's RV64 loop

  The loop calls Step for each opcode. The proof is an induction on the bytes of
  the script that are left.

  Checked claims:
  * From any place in a script the loop either returns an error, and then the
    Script rule fails on the rest of the script, or it reaches the end of the
    script with the state of the rule.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError Token)
open BtcLean.Script.Interpreter (RunStep run step)

set_option maxRecDepth 100000

/-- The words that the loop keeps in its frame: the link, and the engine in the
argument slot of its caller. -/
def Holding (link vm sp : Word) (m : Memory) : Prop :=
  readLE m sp 8 = link ∧ readLE m (sp + word 32) 8 = vm

/-- The loop calls Step at the place `w`. The word `link` is the return address of
the loop. -/
structure Round (j : Job) (w : Turn) (link : Word) (s : State) : Prop where
  /-- Execution is at the entry of Step. -/
  pc : s.pc = btcdRV64EngineStepBase
  /-- Step returns to the loop. -/
  back : s.regs 1 = btcdRV64ExecuteLoopBase + word 40
  /-- The stack pointer. -/
  stack : s.regs 2 = w.a.sp
  /-- The goroutine. -/
  thread : s.regs 27 = w.g
  /-- The engine. -/
  self : s.regs 10 = j.pl.vm
  /-- The memory holds the state of the rule. -/
  ready : Ready (j.under 256) w s.mem
  /-- The frame of the loop. -/
  kept : Holding link j.pl.vm w.a.sp s.mem

/-- The loop returned an error to its caller. -/
def Broke (j : Job) (w : Turn) (link : Word) (s t : State) : Prop :=
  t.pc = link &&& ~~~1 ∧ t.regs 2 = w.a.sp + 24 ∧ t.regs 27 = w.g ∧ t.regs 10 ≠ 0 ∧
    ∃ cost, GoSpent j.H w.a.sp (stretchWords j w) cost s.mem t.mem

/-- Step is at the end of the script, at the place `w'`. -/
def Reached (j : Job) (w w' : Turn) (link : Word) (s t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + word 272 ∧ t.regs 2 = w.a.sp - word 256 ∧
    t.regs 27 = w.g ∧ t.regs 5 = j.pl.vm ∧
    Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp t.mem ∧
    Holding link j.pl.vm w.a.sp t.mem ∧ Ready (j.under 256) w' t.mem ∧
    w'.pos = j.ctx.script.length ∧ ∃ cost, Went (j.under 256) w w' cost s.mem t.mem

variable {j : Job} {lib : Library} {w w' : Turn} {link : Word} {s : State} {m heap : Memory}
  {cost : Nat}

/-- The frame of the loop survives a stretch. -/
theorem Holding.stretch (k : Holding link j.pl.vm w.a.sp m) (h : Ready (j.under 256) w m)
    (top : 40 ≤ w.a.top) (spent : GoSpent j.H w.a.sp (stretchWords j w) cost m heap) :
    Holding link j.pl.vm w.a.sp heap := by
  have one := h.stretch_word (off := 0) (n := 8) spent (.inl le_rfl) (by omega)
  rw [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at one
  exact ⟨one.trans k.1, (h.stretch_word (off := 32) (n := 8) spent (.inr (by decide))
    (by omega)).trans k.2⟩

/-- Step returned an error to the loop, and the loop returns it. -/
theorem breaks {r : Nat → Word} (loop : Linked j.p w.I heap (btcdRV64ExecuteLoopBase,
      btcdRV64ExecuteLoop)) (f : GoFrame j.p j.H w.a w.g w.I heap heap) (top : 40 ≤ w.a.top)
    (kept : Holding link j.pl.vm w.a.sp heap) (stack : r 2 = w.a.sp) (thread : r 27 = w.g)
    (bad : r 11 ≠ 0) :
    CheckedArrives j.p ⟨btcdRV64ExecuteLoopBase + word 40, r, heap⟩ fun t =>
      t.pc = link &&& ~~~1 ∧ t.regs 2 = w.a.sp + 24 ∧ t.regs 27 = w.g ∧ t.regs 10 ≠ 0 ∧
        t.mem = heap := by
  have slot : DataAccess j.p.readable w.a.sp 8 := by
    have := f.load (off := 0) (by omega) rfl
    rwa [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at this
  obtain ⟨t, path, pc, sp, g, res, mem⟩ := Rounds.stops loop.2.2 loop.1 stack bad slot kept.1
  exact ⟨t, path, pc, sp, g.trans thread, by rw [res]; exact bad, mem⟩

/-- Step returned nil and is not done, so the loop calls it again. -/
theorem enters {r : Nat → Word} (loop : Linked j.p w.I m (btcdRV64ExecuteLoopBase,
      btcdRV64ExecuteLoop)) (ready : Ready (j.under 256) w m) (top : 40 ≤ w.a.top)
    (kept : Holding link j.pl.vm w.a.sp m) (stack : r 2 = w.a.sp) (thread : r 27 = w.g)
    (more : r 10 = 0) (good : r 11 = 0) :
    CheckedArrives j.p ⟨btcdRV64ExecuteLoopBase + word 40, r, m⟩ fun t =>
      Round j w link t ∧ t.mem = m := by
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, mem1⟩ := Rounds.again loop.2.2 loop.1 more good
  dsimp only at pc1 sp1 g1 mem1
  subst pc1 mem1
  have whole := ready.frame.held.base ready.frame.held.read
  have area : Span j.p.readable w.a.sp 40 :=
    ⟨by have := whole.1; omega, fun i hi => whole.2 i (by omega)⟩
  obtain ⟨⟨_, r2, m2⟩, path', pc2, link2, sp2, g2, self2, mem2⟩ := Rounds.calls loop.2.2 loop.1
    (sp1.trans stack) area ready.frame.aligned kept.2
  dsimp only at pc2 link2 sp2 g2 self2 mem2
  subst pc2 mem2
  exact ⟨_, path.trans path', ⟨rfl, link2, sp2, g2.trans (g1.trans thread), self2, ready, kept⟩,
    rfl⟩

/-- The loop runs a script from any place to its end, or it returns an error. -/
theorem rounds (N : StepNeeds j lib)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop))
    (top : 40 ≤ w.a.top) (spare : j.H.charge 24 ≤ w.spare) (lt : w.pos < j.ctx.script.length)
    (h : Round j w link s) :
    Served j.p lib (fun t =>
      (∃ e, run j.ctx (j.ctx.script.drop w.pos) w.st = .error e ∧ Broke j w link s t) ∨
      ∃ w', Relation.ReflTransGen (RunStep j.ctx) (j.ctx.script.drop w.pos, w.st) ([], w'.st) ∧
        Reached j w w' link s t) s := by
  induction left : j.ctx.script.length - w.pos using Nat.strong_induction_on
    generalizing w s with
  | _ n ih =>
  subst left
  obtain ⟨pc, r, m⟩ := s
  obtain ⟨rfl, back, stack, thread, self, ready, kept⟩ := h
  dsimp only at back stack thread self ready kept
  obtain ⟨t, rest, read, parses⟩ := ready.token_read lt
  change Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest) at read
  have cursor := Spend.tokenCursor lt read
  have even : btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 := by
    decide
  have split := List.drop_eq_getElem_cons lt
  have roomy := Roomy.of_small t.opcode ready.holds.engine.wide.1 ready.small
  refine (step_opcode N ready.toPrimed roomy spare lt read parses stack thread self).bind
    fun ⟨pc1, r1, m1⟩ out => ?_
  rcases out with ⟨e, bad, ⟨pc1, sp1, g1, err⟩, cost, spent⟩ |
    ⟨w1, good, pos1, pc1, sp1, g1, five, keeps, ready1, went⟩
  · dsimp only at pc1 sp1 g1 err spent
    rw [back, even] at pc1
    subst pc1
    replace spent := loop_stretch spent
    obtain ⟨same, frame1⟩ := ready.stretch spent
    have code1 := own _ _ (j.steady _ _ _ m1 ready.extra fun x mem => ⟨mem, same x mem⟩)
    refine Served.block (breaks code1 frame1 top (kept.stretch ready top spent) sp1 g1 err)
      fun t ⟨pc2, sp2, g2, res, mem2⟩ => .done (.inl ⟨e, ?_, pc2, sp2, g2, res, cost, ?_⟩)
    · rw [split, Script.Interpreter.run_cons_of_read _ read, cursor.1, bad]
    · rw [mem2]
      exact spent
  · dsimp only at pc1 sp1 g1 five keeps ready1 went
    subst pc1
    have code1 := (N.code _ _ ready1.extra).step
    have loop1 := own _ _ ready1.extra
    have e1 : Engine j.p w1.I j.ctx j.pl m1 := ready1.holds.engine
    have hold1 := kept.stretch ready top (loop_stretch went.spent)
    obtain ⟨sameA, sameG, sameS⟩ := went.same
    have frame1 : GoFrame j.p j.H w.a w1.g w1.I m1 m1 := sameA ▸ ready1.frame
    have low1 := frame1.callee (k := 256) (d := w.a.depth - 256) (top := 272)
      (by have := ready.area.1; change j.need + 256 ≤ _ at this; omega) (by omega) rfl
    have area1 : Span j.p.readable (w.a.sp - word 256) 272 := low1.held.base low1.held.read
    have suffix : rest = j.ctx.script.drop w1.pos := by
      rw [pos1, ← cursor.1]
      exact cursor.2.2
    have more : w.pos < w1.pos := by
      have := cursor.2.1
      omega
    have next : RunStep j.ctx (j.ctx.script.drop w.pos, w.st) (j.ctx.script.drop w1.pos, w1.st) :=
      ⟨_, _, t, split, by rw [← suffix]; exact read, by
        dsimp only
        rw [← suffix, cursor.1]
        exact good⟩
    obtain ⟨⟨_, len, _, place, clear⟩, inside⟩ := ready1.token
    refine Served.block (Stepping.looks code1.2.2 code1.1 five e1.read e1.lined.1 clear place len
      e1.size.2.2 inside) fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2, five2, mem2⟩ => ?_
    dsimp only at pc2 sp2 g2 five2 mem2
    subst pc2 mem2
    split
    · rename_i lt1
      refine Served.block (Stepping.goes_on code1.2.2 code1.1 (sp2.trans sp1)
        (slot_first 8 area1 low1.aligned (by decide) (by decide)) keeps.1)
        fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, more3, good3, mem3⟩ => ?_
      dsimp only at pc3 sp3 g3 more3 good3 mem3
      rw [back, even] at pc3
      subst pc3 mem3
      refine Served.block (enters (link := link) loop1 ready1 (by rw [sameA]; exact top)
        (by rw [sameA]; exact hold1) (by rw [sp3, sameA]; exact BitVec.sub_add_cancel _ _)
        (g3.trans (g2.trans (g1.trans sameG.symm))) more3 good3) fun u ⟨round, mem4⟩ => ?_
      refine (ih (j.ctx.script.length - w1.pos) (by omega) (w := w1) (by rw [sameA]; exact top)
        (by rw [sameS]; exact spare) lt1 round rfl).mono fun t out => ?_
      rcases out with ⟨e, bad, pc6, sp6, g6, err, cost, spent⟩ | ⟨w2, path, there⟩
      · rw [mem4] at spent
        refine .inl ⟨e, ?_, pc6, by rw [sp6, sameA], g6.trans sameG, err, _,
          went.spent_trans (w' := w1) spent⟩
        rw [split, Script.Interpreter.run_cons_of_read _ read, cursor.1, good, suffix]
        exact bad
      · obtain ⟨pc6, sp6, g6, five6, keeps6, hold6, ready6, pos6, cost, went6⟩ := there
        rw [mem4] at went6
        rw [sameA] at sp6 keeps6 hold6
        exact .inr ⟨w2, .head next path, pc6, sp6, g6.trans sameG, five6, keeps6, hold6, ready6,
          pos6, _, went.trans went6⟩
    · rename_i last
      replace last : j.ctx.script.length ≤ w1.pos := Nat.not_lt.mp last
      refine .done (.inr ⟨w1, ?_, rfl, sp2.trans sp1, g2.trans g1, five2, ?_, hold1, ready1, ?_, _,
        went⟩)
      · have finish : j.ctx.script.drop w1.pos = [] := List.drop_eq_nil_of_le last
        rw [finish] at next
        exact .single next
      · rw [← back]
        exact keeps
      · exact Nat.le_antisymm inside last

end BtcLean.Impl.ISA.RV64.Loop
