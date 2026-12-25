import BtcLean.Impl.ISA.X86.LoopSettled

/-!
  # The last script of a P2SH input on x86-64

  The redeem script is the third script of the engine. After it Step reports the
  end of the list.

  Checked claims:
  * The loop runs the redeem script from any place to its end. Its outcome is the
    one of the Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState ScriptError)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

/-- The main stack of a result. -/
def stackOf : Except ScriptError ExecState → Except ScriptError (List (List UInt8))
  | .ok st => .ok st.stack
  | .error e => .error e

/-- The rule for a list with one script. -/
theorem single_script (ctx : Context) (script : List UInt8) (stack : List (List UInt8)) :
    evalList ctx [script] stack =
      stackOf (run { ctx with script := script } script (.initial stack 0)) := by
  rw [evalList]
  cases run { ctx with script := script } script (.initial stack 0) <;> rfl

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {s : State} {d e : Nat}

/-- The redeem script runs to its end, and the engine is done. -/
theorem last_script (N : StepNeeds j lib d) (T : TurnCode j lib e)
    (third : j.pl.index = 2 ∧ j.pl.count = 3)
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (rich : 2 * j.H.charge 24 ≤ w.spare)
    (lt : w.pos < j.ctx.script.length) (h : Round j w link s)
    (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) :
    Served j.p lib (Outcome j w link
      (Accepted (stackOf (run j.ctx (j.ctx.script.drop w.pos) w.st))) s) s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  refine (runs_out N T top (by omega) canonical lt h).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (.inl ⟨by rw [bad]; exact id, broke⟩)
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have plain1 : readLE t.mem (j.pl.vm + 392) 8 = 0 :=
    (went.rest_read ready (o := 384) (k := 48) 392 8 (by simp [restWords, word]) (by decide)).trans
      plain
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  have enough : _ + w1.spare ≤ j.H.room t.mem := ready1.enough
  have spare : 2 * j.H.charge 24 ≤ w1.spare := by
    rw [sameS]
    exact rich
  refine (advances (S := fun _ => ([], 0, 0)) (T.clear _ _ ready1.extra)
    (T.code _ _ ready1.extra).tables ready1 T.deep top closed (by omega)
    (by rw [third.2]; decide) (.inr (.inr (.inl ⟨third.1, .inl plain1⟩)))
    (version _ _ ready1.extra) (fun i one two => absurd two (by omega)) (by decide) run1 self
    keeps hold).bind fun u T => ?_
  change Served j.p lib _ u
  rw [show nextIndex (fun _ => ([], 0, 0)) (j.pl.index + 1) j.pl.count = 3 by
    rw [third.1, third.2]
    exact ite_eq_right fun yes => absurd yes.1 (by decide)] at T
  have ended : Ended j w1 link t.mem u :=
    ⟨T.run, ⟨T.reply.1.trans (ite_eq_right (by omega)), T.reply.2⟩, T.hold, ready1, T.spent, 3,
      T.index, by omega, by decide⟩
  obtain ⟨items, eq, halted⟩ := ended.halted
  have grown := T.spent.grown.room
  refine .done (.inr ⟨items, j.ctx, j.pl, w1, t.mem, ?_, {
    halted := halted
    place := ⟨rfl, rfl, rfl, rfl, rfl⟩
    same := ⟨sameA, sameG⟩
    room := by omega
    plain := plain1
    spent := ⟨_, loop_stretch went.spent⟩ }⟩)
  rw [result, ← eq]
  exact Iff.rfl

end BtcLean.Impl.ISA.X86.Loop
