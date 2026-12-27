import BtcLean.Impl.ISA.X86.LoopOver

/-!
  # One script in btcd's loop on x86-64

  The redeem script and the witness script come from the memory, so the loop for them works
  on another list. The return of the loop is the same for each start of the loop, so that
  the proofs for the scripts can be put together from the last one to the first one.

  Checked claims:
  * The loop runs a script from any place to its end, and no conditional is open
    there. Else it returns an error, and the Script rule fails too.
  * The return after a change of the script is the return from the time before it.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context)
open BtcLean.Script.Interpreter (run run_nil run_eq_of_reflTransGen_runStep)

/-- A script of the same engine. Only the list of scripts can be another one. -/
def SamePlace (j : Job) (ctx : Context) (pl : Place) : Prop :=
  pl.vm = j.pl.vm ∧ pl.main = j.pl.main ∧ pl.alt = j.pl.alt ∧ pl.tap = j.pl.tap ∧
    ctx.sigVersion = j.ctx.sigVersion ∧ pl.rows = j.pl.rows

variable {j : Job} {lib : Library} {w w1 w2 : Turn} {link : Word} {s v : State} {m1 m2 : Memory}
  {c2 d e : Nat} {ctx : Context} {pl : Place} {good : Prop} {ex : List (Word × Nat)}

/-- The words that a script may change. -/
theorem SamePlace.words (h : SamePlace j ctx pl) :
    stretchWords (j.next ctx pl) w = stretchWords j w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold stretchWords cells Job.next
  dsimp only
  rw [h1, h2, h3, h4, h5, h6]

/-- The return after a change of the script, as the return from the time before it. -/
theorem Over.placed (h : Over (j.next ctx pl) w2 link ex good m2 v) (place : SamePlace j ctx pl)
    (same : w2.a = w1.a ∧ w2.g = w1.g ∧ w2.conds = w1.conds ∧ w2.room = w1.room)
    (wide : GoSpent j.H w1.a.sp (stretchWords j w1) c2 m1 m2) : Over j w1 link ex good m1 v := by
  obtain ⟨cost, spent⟩ := h.spent
  have run := h.run
  have words : stretchWords j w2 = stretchWords j w1 := by
    unfold stretchWords
    rw [same.1, same.2.2.1, same.2.2.2]
  unfold wholeWords at spent
  rw [place.words, words, same.1] at spent
  rw [same.1, same.2.1] at run
  exact Over.after (heap := m2) ⟨run, h.verdict, cost, spent⟩
    (wide.wider (fun _ => List.mem_append_right _) le_rfl)

/-- The loop runs a script to its end, or it returns an error. -/
theorem runs_out (N : StepNeeds j lib d) (T : TurnCode j lib e) (top : 64 ≤ w.a.top)
    (spare : j.H.charge 24 ≤ w.spare) (canonical : link.toNat < 2 ^ 47)
    (lt : w.pos < j.ctx.script.length) (h : Approach j w link s) :
    Served j.p lib (fun t =>
      (∃ e, run j.ctx (j.ctx.script.drop w.pos) w.st = .error e ∧ Broke j w link s t) ∨
      ∃ w', run j.ctx (j.ctx.script.drop w.pos) w.st = .ok w'.st ∧ w'.st.conditions = [] ∧
        Reached j w w' link s t) s := by
  refine (rounds N T.loop (by omega) spare canonical lt h).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, steps, there⟩
  · exact .done (.inl ⟨e, bad, broke⟩)
  have result := run_eq_of_reflTransGen_runStep steps
  dsimp only at result
  rw [run_nil] at result
  by_cases closed : w1.st.conditions = []
  · rw [ite_eq_left (by simpa using closed)] at result
    exact .done (.inr ⟨w1, result, closed, there⟩)
  rw [ite_eq_right (by simpa using closed)] at result
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  refine (open_breaks T ready1 top canonical closed (by rw [sameS]; exact spare) run1 self keeps
    hold).mono fun t broke => .inl ⟨.unbalancedConditional, result, ?_⟩
  obtain ⟨run2, bad, cost', spent⟩ := broke
  rw [sameA, sameG] at run2
  exact ⟨run2, bad, _, went.spent_trans (w' := w1) spent⟩

end BtcLean.Impl.ISA.X86.Loop
