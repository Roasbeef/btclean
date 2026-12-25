import BtcLean.Impl.ISA.X86.LoopSettled

/-!
  # The last script in btcd's loop on x86-64

  The last script is the redeem script of a P2SH input, or it is a witness script. After it
  Step reports the end of the list, and the loop checks the stack.

  Checked claims:
  * The loop runs the script from any place to its end and returns nil exactly if the final
    stack meets the rule.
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

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {s : State} {d e : Nat} {clean : Bool}

/-- The last script of the list runs to its end. Then the loop checks the stack and
returns. -/
theorem last_runs (N : StepNeeds j lib d) (T : TurnCode j lib e)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H e I m)
    (last : j.pl.count = j.pl.index + 1) (few : j.pl.count < 2 ^ 61)
    (kind : (j.pl.index = 2 ∧ (readLE s.mem (j.pl.vm + 392) 8 = 0 ∨
      ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)) ∨ 3 ≤ j.pl.index)
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (rich : 2 * j.H.charge 24 ≤ w.spare)
    (lt : w.pos < j.ctx.script.length)
    (rules : ∀ I m heap, Engine j.p I j.ctx j.pl m →
      readLE m (j.pl.vm + 392) 8 = readLE s.mem (j.pl.vm + 392) 8 →
      readLE m (j.pl.vm + 384) 8 = readLE s.mem (j.pl.vm + 384) 8 →
      (∀ x, I x → heap x = m x) → (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) →
      FinalCheck.Rules j.p j.pl.vm heap true clean) (h : Round j w link s) :
    Served j.p lib (Over j w link []
      (∃ st, run j.ctx (j.ctx.script.drop w.pos) w.st = .ok st ∧ TopTrue clean st.stack) s.mem)
      s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  refine (runs_out N T top (by omega) canonical lt h).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (broke.over fun ⟨_, ok, _⟩ => nomatch bad.symm.trans ok)
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have program : readLE t.mem (j.pl.vm + 392) 8 = readLE s.mem (j.pl.vm + 392) 8 :=
    went.rest_read ready (o := 384) (k := 48) 392 8 (by simp [restWords, word]) (by decide)
  have number : readLE t.mem (j.pl.vm + 384) 8 = readLE s.mem (j.pl.vm + 384) 8 :=
    went.rest_read ready (o := 384) (k := 48) 384 8 (by simp [restWords, word]) (by decide)
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  have enough : _ + w1.spare ≤ j.H.room t.mem := ready1.enough
  rw [sameS] at enough
  refine (advances (S := fun _ => ([], 0, 0)) (T.clear _ _ ready1.extra)
    (T.code _ _ ready1.extra).tables ready1 T.deep top closed (by omega) few
    (kind.elim (fun two => .inr (.inr (.inl ⟨two.1, two.2.imp (fun none => program.trans none)
      fun mark => mark _ _ ready1.extra⟩))) fun more => .inr (.inr (.inr more)))
    (version _ _ ready1.extra) (fun i one two => absurd two (by omega)) (by decide) run1 self
    keeps hold).bind fun u T' => ?_
  change Served j.p lib _ u
  rw [show nextIndex (fun _ => ([], 0, 0)) (j.pl.index + 1) j.pl.count = j.pl.count by
    rw [← last]
    exact ite_eq_right fun yes => absurd yes.1 (Nat.lt_irrefl _)] at T'
  have ended : Ended j w1 link t.mem u :=
    ⟨T'.run, ⟨T'.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T'.reply.2⟩, T'.hold, ready1,
      T'.spent, _, T'.index, le_rfl, by omega⟩
  obtain ⟨items, eq, halted⟩ := ended.halted
  have grown := T'.spent.grown.room
  have others := (ready1.turn_kept (advance_turn T'.spent)).2
  refine (halted.leaves (clean := clean) T C top ?_ canonical (by omega) fun heap one two =>
    rules _ _ _ ready1.holds.engine program number
      (fun x mem => (one x mem).trans (halted.kept.1 x mem))
      fun x mem => (two x mem).trans (others x mem)).mono fun v L => ?_
  · have := T.deep
    have : j.need + 256 ≤ w1.a.depth := ready1.area.1
    omega
  refine (L.over.congr ?_).back went
  rw [← eq]
  exact ⟨fun good => ⟨_, result, good⟩, fun ⟨_, ok, good⟩ => Except.ok.inj (result.symm.trans ok) ▸
    good⟩

end BtcLean.Impl.ISA.X86.Loop
