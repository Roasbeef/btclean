import BtcLean.Impl.ISA.LoopStretch
import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.LoopRoundsCode
import BtcLean.Impl.ISA.X86.LoopStep
import BtcLean.Script.Interpreter.RunStep

/-!
  # All opcodes of one script in btcd's x86-64 loop

  The loop calls Step for each opcode. The proof is an induction on the bytes of
  the script that are left.

  Checked claims:
  * From any place in a script the loop either returns an error, and then the
    Script rule fails on the rest of the script, or it reaches the end of the
    script with the state of the rule.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)
open BtcLean.Script.Interpreter (RunStep run)

set_option maxRecDepth 65536

/-- The words that the loop keeps in its frame: the link, and the engine in the
argument slot of its caller. The offsets start at the entry of Step. -/
def Holding (link vm sp : Word) (m : Memory) : Prop :=
  readLE m (sp + word 32) 8 = link ∧ readLE m (sp + word 40) 8 = vm

/-- The loop calls Step at the place `w`. The word `link` is the return address of
the loop. -/
structure Round (j : Job) (w : Turn) (link : Word) (s : State) : Prop where
  /-- Execution is at the entry of Step. -/
  step : AtStep j w s
  /-- Step returns to the loop. -/
  back : readLE s.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 31
  /-- The frame of the loop. -/
  kept : Holding link j.pl.vm w.a.sp s.mem

/-- The loop returned an error to its caller. -/
def Broke (j : Job) (w : Turn) (link : Word) (s t : State) : Prop :=
  Runs link (w.a.sp + word 40) w.g t ∧ t.regs 0 ≠ 0 ∧
    ∃ cost, GoSpent j.H w.a.sp (stretchWords j w) cost s.mem t.mem

/-- Step is at the end of the script, at the place `w'`. -/
def Reached (j : Job) (w w' : Turn) (link : Word) (s t : State) : Prop :=
  Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g t ∧ t.regs 0 = j.pl.vm ∧
    Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp t.mem ∧
    Holding link j.pl.vm w.a.sp t.mem ∧ Ready (j.under 256) w' t.mem ∧
    w'.pos = j.ctx.script.length ∧ ∃ cost, Went (j.under 256) w w' cost s.mem t.mem

variable {j : Job} {lib : Library} {w w' : Turn} {link : Word} {s : State} {m heap : Memory}
  {cost d : Nat}

/-- The frame of the loop survives a stretch. -/
theorem Holding.stretch (k : Holding link j.pl.vm w.a.sp m) (h : Ready (j.under 256) w m)
    (top : 48 ≤ w.a.top) (spent : GoSpent j.H w.a.sp (stretchWords j w) cost m heap) :
    Holding link j.pl.vm w.a.sp heap :=
  ⟨(h.stretch_word (off := 32) (n := 8) spent (.inr (by decide)) (by omega)).trans k.1,
    (h.stretch_word (off := 40) (n := 8) spent (.inr (by decide)) (by omega)).trans k.2⟩

private theorem up (sp : Word) (k : Nat) : sp + 8 + word k = sp + word (8 + k) := by
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

/-- The loop runs a script from any place to its end, or it returns an error. -/
theorem rounds (N : StepNeeds j lib d)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop))
    (top : 48 ≤ w.a.top) (spare : j.H.charge 24 ≤ w.spare) (canonical : link.toNat < 2 ^ 47)
    (lt : w.pos < j.ctx.script.length) (h : Round j w link s) :
    Served j.p lib (fun t =>
      (∃ e, run j.ctx (j.ctx.script.drop w.pos) w.st = .error e ∧ Broke j w link s t) ∨
      ∃ w', Relation.ReflTransGen (RunStep j.ctx) (j.ctx.script.drop w.pos, w.st) ([], w'.st) ∧
        Reached j w w' link s t) s := by
  induction left : j.ctx.script.length - w.pos using Nat.strong_induction_on
    generalizing w s with
  | _ n ih =>
  subst left
  obtain ⟨at_, back, kept⟩ := h
  have ready := at_.ready
  have user := at_.user
  obtain ⟨t, rest, read, parses⟩ := ready.token_read lt
  change Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest) at read
  have cursor := Spend.tokenCursor lt read
  have split := List.drop_eq_getElem_cons lt
  have deep : 256 ≤ w.a.depth := by
    have := ready.area.1
    change j.need + 256 ≤ _ at this
    omega
  refine (step_opcode N at_.call
    (.of_small _ at_.ready.holds.engine.wide.1 at_.ready.small) spare lt read parses).bind fun s1
      out => ?_
  rcases out with ⟨e, bad, ⟨run1, err⟩, cost, spent⟩ |
    ⟨w1, good, pos1, run1, zero, keeps, ready1, went⟩
  · replace spent := loop_stretch spent
    rw [back] at run1
    obtain ⟨same, frame1⟩ := ready.stretch spent
    have code1 := own _ _ (j.steady _ _ _ s1.mem ready.extra fun x mem => ⟨mem, same x mem⟩)
    have hold1 := kept.stretch ready top spent
    have area : UserSpan j.p.readable (w.a.sp + 8) 40 :=
      user.read (frame1.held.high (off := 8) (n := 40) frame1.held.read (by omega))
    have link1 : readLE s1.mem (w.a.sp + 8 + word 24) 8 = link := by
      rw [up]
      exact hold1.1
    refine Served.block (Rounds.stops code1.2.2 code1.1 run1 err area (by rwa [link1]))
      fun s2 ⟨run2, res, mem2⟩ => .done (.inl ⟨e, ?_, ?_, ?_, cost, ?_⟩)
    · rw [split, Script.Interpreter.run_cons_of_read _ read, cursor.1, bad]
    · rwa [link1, up] at run2
    · rw [res]
      exact err
    · rw [mem2]
      exact spent
  · rw [back] at keeps
    have code1 := (N.code _ _ ready1.extra).step
    have loop1 := own _ _ ready1.extra
    have e1 : Engine j.p w1.I j.ctx j.pl s1.mem := ready1.holds.engine
    have hold1 := kept.stretch ready top (loop_stretch went.spent)
    obtain ⟨sameA, sameG, sameS⟩ := went.same
    have frame1 : GoFrame j.p j.H w.a w1.g w1.I s1.mem s1.mem := sameA ▸ ready1.frame
    have low1 := frame1.callee (k := 248) (d := w.a.depth - 248) (top := 264) (by omega)
      (by omega) rfl
    have area1 : UserSpan j.p.readable (w.a.sp - word 248) 264 :=
      user.read (low1.held.base low1.held.read)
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
    refine Served.block (Stepping.looks code1.2.2 code1.1 user run1 zero e1.read clear place len
      e1.size.2.2 inside) fun s2 ⟨run2, zero2, mem2⟩ => ?_
    split at run2
    · rename_i lt1
      refine Served.block (Stepping.goes_on (by rw [mem2]; exact code1.2.2) code1.1 run2 area1 (by
        rw [mem2, keeps.1]
        decide)) fun s3 ⟨run3, more3, good3, mem3⟩ => ?_
      rw [mem2] at mem3
      rw [mem2, keeps.1, show w.a.sp - word 248 + word 256 = w.a.sp + 8 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at run3
      have high : UserSpan j.p.readable (w.a.sp + 8) 40 :=
        user.read (frame1.held.high (off := 8) (n := 40) frame1.held.read (by omega))
      have hole : w.a.sp + 8 - 8 = w.a.sp := BitVec.add_sub_cancel _ _
      have slot : UserSpan j.p.writable (w.a.sp + 8 - 8) 8 := by
        rw [hole]
        have := user.write (frame1.held.high (off := 0) (n := 8) frame1.held.write (by omega))
        rwa [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at this
      refine Served.block (Rounds.again (vm := j.pl.vm) (by rw [mem3]; exact loop1.2.2) loop1.1
        run3 more3 good3 high (by rw [mem3, up]; exact hold1.2) slot) fun s4 ⟨enters, self4⟩ => ?_
      have there := keeps.1
      rw [show w.a.sp - word 248 + word 248 = w.a.sp from BitVec.sub_add_cancel _ _] at there
      have mem4 : s4.mem = s1.mem := by
        rw [enters.2, mem3, hole]
        exact store_same there
      have run4 := enters.1
      rw [hole] at run4
      refine (ih (j.ctx.script.length - w1.pos) (by omega) (w := w1) (by rw [sameA]; exact top)
        (by rw [sameS]; exact spare) lt1 ⟨⟨by rw [sameA, sameG]; exact run4, by
          rw [sameA, mem4, there]
          decide, user, self4, by rw [mem4]; exact ready1⟩, by rw [sameA, mem4]; exact there,
          by rw [sameA, mem4]; exact hold1⟩ rfl).mono fun u out => ?_
      rcases out with ⟨e, bad, run6, err, cost, spent⟩ | ⟨w2, path, there⟩
      · rw [sameA, sameG] at run6
        rw [mem4] at spent
        refine .inl ⟨e, ?_, run6, err, _, went.spent_trans (w' := w1) spent⟩
        rw [split, Script.Interpreter.run_cons_of_read _ read, cursor.1, good, suffix]
        exact bad
      · obtain ⟨run6, five6, keeps6, hold6, ready6, pos6, cost, went6⟩ := there
        rw [sameA, sameG] at run6
        rw [sameA] at keeps6 hold6
        rw [mem4] at went6
        exact .inr ⟨w2, .head next path, run6, five6, keeps6, hold6, ready6, pos6, _,
          went.trans went6⟩
    · rename_i last
      replace last : j.ctx.script.length ≤ w1.pos := Nat.not_lt.mp last
      refine .done (.inr ⟨w1, ?_, run2, zero2, by rw [mem2]; exact keeps, by rw [mem2]; exact hold1,
        by rw [mem2]; exact ready1, Nat.le_antisymm inside last, _, by rw [mem2]; exact went⟩)
      have finish : j.ctx.script.drop w1.pos = [] := List.drop_eq_nil_of_le last
      rw [finish] at next
      exact .single next

end BtcLean.Impl.ISA.X86.Loop
