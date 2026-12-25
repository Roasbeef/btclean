import BtcLean.Impl.ISA.LoopVerdict
import BtcLean.Impl.ISA.X86.LoopForward
import BtcLean.Impl.ISA.X86.LoopHalted
import BtcLean.Script.Interpreter.RunStep

/-!
  # The outcome of btcd's loop for the scripts of a P2SH input on x86-64

  The third script comes from the memory, so the loop for it works on another
  list. The outcome is the same for each start of the loop, so that the proofs
  for the scripts can be put together from the last one to the first one.

  Checked claims:
  * The loop runs a script from any place to its end, and no conditional is open
    there. Else it returns an error, and the Script rule fails too.
  * An outcome after some steps of the loop is an outcome from their start.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context)
open BtcLean.Script.Interpreter (run run_nil run_eq_of_reflTransGen_runStep)

/-- A script of the same engine. Only the list of scripts can be another one. -/
def SamePlace (j : Job) (ctx : Context) (pl : Place) : Prop :=
  pl.vm = j.pl.vm ∧ pl.main = j.pl.main ∧ pl.alt = j.pl.alt ∧ pl.tap = j.pl.tap ∧
    ctx.sigVersion = j.ctx.sigVersion

/-- All scripts ran, and the main stack has the given items. The last script has
the context `ctx` and the place `pl`. It ended at the place `w'` with the memory
`m`. -/
structure Settled (j : Job) (w : Turn) (link : Word) (items : List Item) (ctx : Context)
    (pl : Place) (w' : Turn) (m : Memory) (s t : State) : Prop where
  /-- The engine is done. -/
  halted : Halted (j.next ctx pl) w' link items m t
  /-- It is still the same engine. -/
  place : SamePlace j ctx pl
  /-- The stack and the goroutine are the same. -/
  same : w'.a = w.a ∧ w'.g = w.g
  /-- There is heap for the last check. -/
  room : j.H.charge 24 ≤ j.H.room t.mem
  /-- There is no witness program. -/
  plain : readLE m (j.pl.vm + 392) 8 = 0
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (stretchWords j w) cost s.mem m

/-- Either the loop returned an error, and `good` does not hold. Or all scripts
ran, and `good` depends on the top item of the main stack. -/
def Outcome (j : Job) (w : Turn) (link : Word) (good : Prop) (s t : State) : Prop :=
  (¬good ∧ Broke j w link s t) ∨ ∃ items ctx pl w' m,
    (good ↔ TopTrue false (items.map Item.bytes)) ∧ Settled j w link items ctx pl w' m s t

variable {j : Job} {lib : Library} {w w1 w2 : Turn} {link : Word} {s u v : State} {m1 : Memory}
  {c1 c2 d e : Nat} {ctx : Context} {pl : Place} {good : Prop}

/-- The words that a script may change. -/
theorem SamePlace.words (h : SamePlace j ctx pl) :
    stretchWords (j.next ctx pl) w = stretchWords j w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold stretchWords cells Job.next
  dsimp only
  rw [h1, h2, h3, h4, h5]

/-- An error after some steps is an error from their start. -/
theorem Broke.before (went : Went (j.under 256) w w1 c1 s.mem m1)
    (wide : GoSpent j.H w1.a.sp (stretchWords j w1) c2 m1 u.mem) (place : SamePlace j ctx pl)
    (same : w2.a = w1.a ∧ w2.g = w1.g ∧ w2.conds = w1.conds ∧ w2.room = w1.room)
    (broke : Broke (j.next ctx pl) w2 link u v) : Broke j w link s v := by
  obtain ⟨run, bad, cost, spent⟩ := broke
  have words : stretchWords j w2 = stretchWords j w1 := by
    unfold stretchWords
    rw [same.1, same.2.2.1, same.2.2.2]
  rw [place.words, words] at spent
  change GoSpent j.H _ _ _ _ _ at spent
  rw [same.1] at run spent
  rw [same.2.1] at run
  rw [went.same.1, went.same.2.1] at run
  exact ⟨run, bad, _, went.spent_trans (w' := w1) (wide.trans spent)⟩

/-- The same for each outcome. -/
theorem Outcome.before (went : Went (j.under 256) w w1 c1 s.mem m1)
    (wide : GoSpent j.H w1.a.sp (stretchWords j w1) c2 m1 u.mem) (place : SamePlace j ctx pl)
    (same : w2.a = w1.a ∧ w2.g = w1.g ∧ w2.conds = w1.conds ∧ w2.room = w1.room)
    (out : Outcome (j.next ctx pl) w2 link good u v) : Outcome j w link good s v := by
  rcases out with ⟨bad, broke⟩ | ⟨items, ctx', pl', w', m, verdict, S⟩
  · exact .inl ⟨bad, broke.before went wide place same⟩
  refine .inr ⟨items, ctx', pl', w', m, verdict, ?_⟩
  obtain ⟨cost, spent⟩ := S.spent
  have words : stretchWords j w2 = stretchWords j w1 := by
    unfold stretchWords
    rw [same.1, same.2.2.1, same.2.2.2]
  rw [place.words, words] at spent
  change GoSpent j.H _ _ _ _ _ at spent
  rw [same.1] at spent
  obtain ⟨p1, p2, p3, p4, p5⟩ := S.place
  obtain ⟨q1, q2, q3, q4, q5⟩ := place
  have plain := S.plain
  change readLE m (pl.vm + 392) 8 = 0 at plain
  rw [q1] at plain
  exact {
    halted := S.halted
    place := ⟨p1.trans q1, p2.trans q2, p3.trans q3, p4.trans q4, p5.trans q5⟩
    same := ⟨(S.same.1.trans same.1).trans went.same.1,
      (S.same.2.trans same.2.1).trans went.same.2.1⟩
    room := S.room
    plain := plain
    spent := ⟨_, went.spent_trans (w' := w1) (wide.trans spent)⟩ }

/-- The loop runs a script to its end, or it returns an error. -/
theorem runs_out (N : StepNeeds j lib d) (T : TurnCode j lib e) (top : 64 ≤ w.a.top)
    (spare : j.H.charge 24 ≤ w.spare) (canonical : link.toNat < 2 ^ 47)
    (lt : w.pos < j.ctx.script.length) (h : Round j w link s) :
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
