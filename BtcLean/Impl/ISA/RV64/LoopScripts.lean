import BtcLean.Impl.ISA.RV64.LoopTurnNeeds
import BtcLean.Impl.ISA.RV64.LoopTurns
import BtcLean.Script.Interpreter.RunStep

/-!
  # btcd's loop over a list of scripts on RV64

  A spend without P2SH and without a witness program runs the scripts of the
  engine's list one after another. The number of scripts is arbitrary.

  Checked claims:
  * If the Script rule fails for one of the scripts, then the loop returns an
    error.
  * Else Step reports the end of the last script, and the main stack is the one
    of the rule.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError)
open BtcLean.Script.Interpreter (run run_nil run_eq_of_reflTransGen_runStep)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {S : Scripts} {link : Word}

/-- A later script does not need more. -/
theorem EndNeeds.at_ (N : EndNeeds j lib S) {i : Nat} (le : j.pl.index ≤ i) :
    EndNeeds (Job.at_ j S i) lib S :=
  ⟨N.code, N.loop, N.clear, N.box, N.deep, N.few, N.version,
    fun I m extra n lt more => N.entry I m extra n lt (Nat.lt_of_le_of_lt le more),
    fun n lt more => N.parsed n lt (Nat.lt_of_le_of_lt le more)⟩

/-- The same under the legacy rules. -/
theorem TurnNeeds.at_ (N : TurnNeeds j lib S) {i : Nat} (le : j.pl.index ≤ i) :
    TurnNeeds (Job.at_ j S i) lib S :=
  ⟨N.toEndNeeds.at_ le, N.base⟩

/-- The Script rule from a place in the script with the number `i` to the end of
the list. -/
def restResult (j : Job) (S : Scripts) (i : Nat) (w : Turn) :
    Except ScriptError (List (List UInt8)) :=
  match run (Job.at_ j S i).ctx ((S i).1.drop w.pos) w.st with
  | .error e => .error e
  | .ok st => evalList j.ctx (scriptsFrom S (i + 1) j.pl.count) st.stack

/-- The result from the start of a script. -/
theorem restResult_start {i spare : Nat} {w : Turn} {stack : List (List UInt8)}
    (lt : i < j.pl.count) :
    restResult j S i (w.start (fun _ => False) stack 0 spare) =
      evalList j.ctx (scriptsFrom S i j.pl.count) stack := by
  rw [scripts_cons lt, evalList]
  rfl

/-- All scripts ran, and the engine is done. The last script ended at the place
`w'` with the memory `m`. -/
structure Finished (j : Job) (S : Scripts) (i : Nat) (w : Turn) (link : Word) (left : Nat)
    (stack : List (List UInt8)) (s t : State) (n : Nat) (w' : Turn) (m : Memory) : Prop where
  /-- Step reported it. -/
  ended : Ended (Job.at_ j S n) w' link m t
  /-- The main stack of the rule. -/
  top : w'.st.stack = stack
  /-- The number of the last script. -/
  last : n < j.pl.count
  /-- It is not before the first one. -/
  later : i ≤ n
  /-- No conditional is open. -/
  closed : w'.st.conditions = []
  /-- The stack and the goroutine are the same. -/
  same : w'.a = w.a ∧ w'.g = w.g
  /-- The heap that is left. -/
  spare : left ≤ w'.spare
  /-- There is no witness program. -/
  plain : readLE m (j.pl.vm + 392) 8 = 0
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (stretchWords (Job.at_ j S i) w) cost s.mem m

/-- The loop runs the scripts of the list from any place on. -/
theorem scripts_run {left : Nat}
    (N : ∀ i < j.pl.count, j.pl.index ≤ i → StepNeeds (Job.at_ j S i) lib)
    (T : TurnNeeds j lib S)
    (solid : ∀ i, i + 1 < j.pl.count → (S i).1 = [] → (S (i + 1)).1 ≠ [])
    (keep : j.H.charge 24 ≤ left) {i : Nat} {w : Turn} {s : State} (lt : i < j.pl.count)
    (from_ : j.pl.index ≤ i)
    (mark : (∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨ 2 ≤ i)
    (inside : w.pos < (S i).1.length) (top : 40 ≤ w.a.top)
    (rich : budget S j.fee (j.H.charge 24) (i + 1) j.pl.count + left ≤ w.spare)
    (h : Round (Job.at_ j S i) w link s) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) :
    Served j.p lib (fun t =>
      (∃ e, restResult j S i w = .error e ∧ Broke (Job.at_ j S i) w link s t) ∨
      ∃ stack, restResult j S i w = .ok stack ∧
        ∃ n w' m, Finished j S i w link left stack s t n w' m) s := by
  induction left' : j.pl.count - i using Nat.strong_induction_on generalizing i w s with
  | _ d ih =>
  subst left'
  have ready : Ready ((Job.at_ j S i).under 256) w s.mem := h.ready
  refine (rounds (N i lt from_) T.loop top (by change j.H.charge 24 ≤ w.spare; omega) inside h.call
    fun t _ _ => .of_small t.opcode h.ready.holds.engine.wide.1 h.ready.small).bind fun t out => ?_
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, steps, there⟩
  · exact .done (.inl ⟨e, by rw [restResult]; exact bad ▸ rfl, broke⟩)
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨pc1, sp1, g1, five, keeps, hold, ready1, pos1, cost, went⟩ := there
  dsimp only at pc1 sp1 g1 five keeps hold ready1 went
  subst pc1
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have result := run_eq_of_reflTransGen_runStep steps
  dsimp only at result
  rw [run_nil] at result
  have plain1 : readLE m (j.pl.vm + 392) 8 = 0 :=
    (went.rest_read ready.toPrimed (o := 384) (k := 48) 392 8 (by simp [restWords, word])
      (by decide)).trans
      plain
  rw [← sameA] at top sp1 keeps hold
  rw [← sameG] at g1
  by_cases closed : w1.st.conditions = []
  swap
  · refine (open_breaks (T.toEndNeeds.at_ from_) ready1 top closed
      (by rw [sameS]; change j.H.charge 24 ≤ _; omega) sp1 g1 five keeps
      hold).mono fun t broke => .inl ⟨.unbalancedConditional, ?_, ?_⟩
    · rw [restResult]
      change (match run (Job.at_ j S i).ctx (List.drop w.pos (Job.at_ j S i).ctx.script) w.st with
        | .error e => _ | .ok st => _) = _
      rw [result, ite_eq_right (by simpa using closed)]
    · obtain ⟨pc2, sp2, g2, bad, cost', spent⟩ := broke
      exact ⟨pc2, sp2.trans (by rw [sameA]), g2.trans sameG, bad, _,
        went.spent_trans (w' := w1) spent⟩
  rw [ite_eq_left (by simpa using closed)] at result
  have whole : restResult j S i w =
      evalList j.ctx (scriptsFrom S (nextIndex S (i + 1) j.pl.count) j.pl.count) w1.st.stack := by
    rw [evalList_next, restResult]
    change (match run (Job.at_ j S i).ctx (List.drop w.pos (Job.at_ j S i).ctx.script) w.st with
        | .error e => _ | .ok st => _) = _
    rw [result]
  refine (forward (T.toEndNeeds.at_ from_) ready1 top closed (fun _ _ _ => T.base) ?_ (.inl plain1)
    (spare := fun n => budget S j.fee (j.H.charge 24) (n + 1) j.pl.count + left)
    (by rw [sameS]; change j.H.charge 24 ≤ _; omega) ?_ sp1 g1 five keeps hold).bind
    fun t out => ?_
  · change Stepping.Default i (readLE m (j.pl.vm + 82) 1) (readLE m (j.pl.vm + 392) 8)
    rw [plain1]
    unfold Stepping.Default
    rcases i with _ | _ | _ | i
    · exact .inl ⟨rfl, (mark.resolve_right (by decide)) _ _ ready1.extra⟩
    · exact .inr (.inl ⟨rfl, (mark.resolve_right (by decide)) _ _ ready1.extra, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, .inl rfl⟩))
    · exact .inr (.inr (.inr (by omega)))
  · intro n small more
    change n < j.pl.count at small
    change i < n at more
    change (S n).1.length * j.fee + (budget S j.fee (j.H.charge 24) (n + 1) j.pl.count + left) +
      j.H.charge 24 ≤ w1.spare
    have one := budget_cons (S := S) (fee := j.fee) (c := j.H.charge 24) small
    have two := budget_le (S := S) (fee := j.fee) (c := j.H.charge 24) (k := j.pl.count)
      (show i + 1 ≤ n from more)
    omega
  change (nextIndex S (i + 1) j.pl.count < j.pl.count ∧ _) ∨
    (j.pl.count ≤ nextIndex S (i + 1) j.pl.count ∧ _) at out
  have grows : i < nextIndex S (i + 1) j.pl.count := by
    unfold nextIndex
    split <;> omega
  rcases out with ⟨more, round, spent⟩ | ⟨done, ended⟩
  swap
  · refine .done (.inr ⟨w1.st.stack, ?_, i, w1, m, ended, rfl, lt, le_rfl, closed, ⟨sameA, sameG⟩,
      by omega, plain1, _, loop_stretch went.spent⟩)
    rw [whole, scripts_nil done]
    rfl
  have some := next_solid solid more
  have wide : GoSpent j.H w1.a.sp (stretchWords (Job.at_ j S i) w1) (j.H.charge 24) m t.mem :=
    turn_spent (advance_turn spent)
  have plain2 : readLE t.mem (j.pl.vm + 392) 8 = 0 := by
    have := read_part (ready1.turn_kept (advance_turn spent)).2
      (ready1.holds.engine.read.field 384 48 (by decide)).1 (off := 8) (k := 8) (by decide)
    change readLE t.mem (j.pl.vm + 384 + word 8) 8 = readLE m (j.pl.vm + 384 + word 8) 8 at this
    rw [show j.pl.vm + 384 + word 8 = j.pl.vm + 392 by rw [BitVec.add_assoc]; rfl] at this
    exact this.trans plain1
  refine (ih _ (by omega) (w := w1.start (fun _ => False) w1.st.stack 0
      (budget S j.fee (j.H.charge 24) (nextIndex S (i + 1) j.pl.count + 1) j.pl.count + left))
    more (by omega) (mark.imp_right (by omega)) (by
      change 0 < _
      exact List.length_pos_iff.mpr some) top le_rfl round plain2 rfl).mono
    fun u out => ?_
  rw [restResult_start more, ← whole] at out
  rcases out with ⟨e, bad, pc2, sp2, g2, err, cost', broke⟩ | ⟨stack, good, n, w2, m2, F⟩
  · exact .inl ⟨e, bad, pc2, sp2.trans (congrArg (·.sp + 24) sameA), g2.trans sameG, err, _,
      went.spent_trans (w' := w1) (wide.trans broke)⟩
  · obtain ⟨cost', spent2⟩ := F.spent
    exact .inr ⟨stack, good, n, w2, m2, { F with
      later := Nat.le_of_lt (Nat.lt_of_lt_of_le grows F.later)
      same := ⟨F.same.1.trans sameA, F.same.2.trans sameG⟩
      spent := ⟨_, went.spent_trans (w' := w1) (wide.trans spent2)⟩ }⟩

end BtcLean.Impl.ISA.RV64.Loop
