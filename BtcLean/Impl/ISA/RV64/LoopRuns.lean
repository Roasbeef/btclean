import BtcLean.Impl.ISA.RV64.LoopTurns
import BtcLean.Script.Interpreter.RunStep

/-!
  # One script in btcd's loop on RV64

  Checked claims:
  * The loop runs a script to its end, or it returns an error. It returns one if
    the Script rule fails for this script.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Script (Token)
open BtcLean.Script.Interpreter (run run_nil run_eq_of_reflTransGen_runStep)

variable {j : Job} {lib : Library} {S : Scripts} {link : Word} {w : Turn} {s : State}

/-- An error at the end of a stretch is an error of the whole. -/
theorem Broke.back {w' : Turn} {s' t : State} {cost : Nat} (h : Broke j w' link s' t)
    (went : Went (j.under 256) w w' cost s.mem s'.mem) : Broke j w link s t := by
  obtain ⟨pc, sp, g, bad, _, spent⟩ := h
  exact ⟨pc, sp.trans (by rw [went.same.1]), g.trans went.same.2.1, bad, _,
    went.spent_trans (w' := w') spent⟩

/-- The loop runs one script, for a stack of any size. The tables of the two stacks have room for
the next opcode. At the end of the script no conditional is open. -/
theorem runs_from (N : StepNeeds j lib) (T : EndNeeds j lib S) (top : 40 ≤ w.a.top)
    (room : j.H.charge 24 ≤ w.spare) (inside : w.pos < j.ctx.script.length)
    (h : AtCall j w link s)
    (roomy : ∀ t rest, Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) =
      some (t, rest) → Roomy j.pl w.st t.opcode) :
    Served j.p lib (fun t =>
      (∃ e, run j.ctx (j.ctx.script.drop w.pos) w.st = .error e ∧ Broke j w link s t) ∨
      ∃ w', run j.ctx (j.ctx.script.drop w.pos) w.st = .ok w'.st ∧ w'.st.conditions = [] ∧
        Reached j w w' link s t) s := by
  refine (rounds N T.loop top room inside h roomy).bind fun t out => ?_
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, steps, there⟩
  · exact .done (.inl ⟨e, bad, broke⟩)
  have result := run_eq_of_reflTransGen_runStep steps
  dsimp only at result
  rw [run_nil] at result
  by_cases closed : w1.st.conditions = []
  · rw [ite_eq_left (by simpa using closed)] at result
    exact .done (.inr ⟨w1, result, closed, there⟩)
  rw [ite_eq_right (by simpa using closed)] at result
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨pc1, sp1, g1, five, keeps, hold, ready1, pos1, cost, went⟩ := there
  dsimp only at pc1 sp1 g1 five keeps hold ready1 went
  subst pc1
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [← sameA] at top sp1 keeps hold
  rw [← sameG] at g1
  exact (open_breaks T ready1 top closed (by rw [sameS]; exact room) sp1 g1 five keeps
    hold).mono fun t broke => .inl ⟨_, result, broke.back went⟩

/-- The loop runs one script within the limit on the items. -/
theorem runs (N : StepNeeds j lib) (T : EndNeeds j lib S) (top : 40 ≤ w.a.top)
    (room : j.H.charge 24 ≤ w.spare) (inside : w.pos < j.ctx.script.length)
    (h : Round j w link s) :
    Served j.p lib (fun t =>
      (∃ e, run j.ctx (j.ctx.script.drop w.pos) w.st = .error e ∧ Broke j w link s t) ∨
      ∃ w', run j.ctx (j.ctx.script.drop w.pos) w.st = .ok w'.st ∧ w'.st.conditions = [] ∧
        Reached j w w' link s t) s :=
  runs_from N T top room inside h.call fun t _ _ =>
    .of_small t.opcode h.ready.holds.engine.wide.1 h.ready.small

end BtcLean.Impl.ISA.RV64.Loop
