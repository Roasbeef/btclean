import BtcLean.Impl.ISA.LoopWitnessRule
import BtcLean.Impl.ISA.RV64.LoopExit
import BtcLean.Impl.ISA.RV64.LoopRuns

/-!
  # The witness script in btcd's loop on RV64

  The witness script of a version-zero program is the last one of the list. After it the
  final check asks for exactly one true item.

  Checked claims:
  * From any place in the witness script the loop returns nil if and only if the script
    runs without an error and leaves exactly one item, which is true.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (Token)
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link : Word} {S : Scripts}
  {s : State}

/-- The policy flag for a clean stack is off. -/
theorem flags_clean (e : Engine j.p w.I j.ctx j.pl m)
    (first : ∀ x, Hits (j.pl.vm, 128) x → heap x = m x) : readLE heap j.pl.vm 4 &&& 32 = 0 := by
  have flags : readLE heap j.pl.vm 4 = readLE m j.pl.vm 4 :=
    read_first (n := 128) first (by have := e.read.1; omega) (by decide)
  rw [flags, e.flags]
  cases j.ctx.flags
  decide +revert +kernel

/-- The final check of a spend with a version-zero program, if the first fields of the engine have
not changed. -/
theorem rules_first (e : Engine j.p w.I j.ctx j.pl m)
    (first : ∀ x, Hits (j.pl.vm, 128) x → heap x = m x)
    (fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0) :
    FinalCheck.Rules j.p j.pl.vm 1 heap true := by
  have part (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part fields (e.read.field 384 48 (by decide)).1 fits
  refine ⟨rfl, flags_clean e first, fun none => mode.2.1 ((part 8 (by decide)).symm.trans none),
    .inl ⟨(part 40 (by decide)).trans (e.tap.trans mode.1), (part 0 (by decide)).trans mode.2.2⟩⟩

/-- The final check of a spend with a version-zero program. -/
theorem rules_clean (e : Engine j.p w.I j.ctx j.pl m) (same : ∀ x, w.I x → heap x = m x)
    (fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0) :
    FinalCheck.Rules j.p j.pl.vm 1 heap true :=
  rules_first e (fun x hit => by
    obtain ⟨o, lt, rfl⟩ := hit.offset
    exact same _ ((e.fixed (j.pl.vm, 128) (.head _)).2 o lt)) fields mode

/-- The loop runs the witness script, which is the last one of the list, and returns. The stack has
any size, and the tables of the two stacks have room for the next opcode. -/
theorem last_exits_from (N : StepNeeds j lib) (T : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib) (top : 48 ≤ w.a.top)
    (last : j.pl.count = j.pl.index + 1)
    (kind : (j.pl.index = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      3 ≤ j.pl.index)
    (inside : w.pos < j.ctx.script.length) (keep : 3 * j.H.charge 24 ≤ w.spare)
    (rules : ∀ heap, (∀ x, w.I x → heap x = s.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = s.mem x) →
        FinalCheck.Rules j.p j.pl.vm 1 heap true) (h : AtCall j w link s)
    (roomy : ∀ t rest, Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) =
      some (t, rest) → Roomy j.pl w.st t.opcode) :
    Served j.p lib (Exited j w link
      (Clean ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  have ready : Primed (j.under 256) w s.mem := h.primed
  refine (runs_from N T (by omega) (by omega) inside h roomy).bind fun t out => ?_
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · refine .done (broke.exits ?_)
    rw [bad]
    exact id
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨pc1, sp1, g1, five, keeps, hold, ready1, pos1, cost, went⟩ := there
  dsimp only at pc1 sp1 g1 five keeps hold ready1 went
  subst pc1
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [← sameA] at top sp1 keeps hold
  rw [← sameG] at g1
  have none (i : Nat) (lt : i < j.pl.count) (more : j.pl.index < i) : False := by omega
  refine (forward T ready1 (by omega) closed (fun i lt more => (none i lt more).elim) ?_
    (.inr fun i lt more => (none i lt more).elim) (spare := fun _ => 0) (by rw [sameS]; omega)
    (fun i lt more => (none i lt more).elim) sp1 g1 five keeps hold).bind fun t out => ?_
  · rcases kind with ⟨two, mark⟩ | three
    · exact .inr (.inr (.inl ⟨two, .inr (mark _ _ ready1.extra)⟩))
    · exact .inr (.inr (.inr three))
  have stop : nextIndex S (j.pl.index + 1) j.pl.count = j.pl.index + 1 :=
    ite_eq_right fun yes => by omega
  rw [stop] at out
  rcases out with ⟨more, _⟩ | ⟨_, ended⟩
  · exact absurd more (by omega)
  have after := ended.spent
  have kept := (ready1.stretch (turn_spent (w := w1) (advance_turn after))).1
  have others := (ready1.turn_kept (advance_turn after)).2
  refine (ended.leaves (clean := true) T.loop C top ?_ ?_ fun heap one two => ?_).mono fun v L => ?_
  · have := T.deep
    have : j.need + 256 ≤ w1.a.depth := ready1.area.1
    omega
  · have one : _ + w1.spare ≤ j.H.room m := ready1.enough
    have two : j.H.room m ≤ j.H.room t.mem + j.H.charge 24 := after.grown.room
    omega
  · have inputs := (ready.stretch (loop_stretch went.spent)).1
    have fields := went.rest ready (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _)))
    exact rules heap (fun x mem => by
        have mem' := (went.inputs x).mpr (.inl mem)
        exact (one x mem').trans ((kept x mem').trans (inputs x mem)))
      fun x mem => (two x mem).trans ((others x mem).trans (fields x mem))
  obtain ⟨more, then_⟩ := L.spent
  refine ⟨L.pc, L.stack.trans (by rw [sameA]), L.thread.trans sameG, ?_, _,
    went.spent_trans (w' := w1) (turn_spent then_)⟩
  rw [result]
  exact L.verdict

/-- The loop runs the witness script, which is the last one of the list, and returns. The items
are within the limit. -/
theorem last_exits (N : StepNeeds j lib) (T : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib) (top : 48 ≤ w.a.top)
    (last : j.pl.count = j.pl.index + 1)
    (kind : (j.pl.index = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      3 ≤ j.pl.index)
    (inside : w.pos < j.ctx.script.length) (keep : 3 * j.H.charge 24 ≤ w.spare)
    (rules : ∀ heap, (∀ x, w.I x → heap x = s.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = s.mem x) →
        FinalCheck.Rules j.p j.pl.vm 1 heap true) (h : Round j w link s) :
    Served j.p lib (Exited j w link
      (Clean ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s :=
  last_exits_from N T C top last kind inside keep rules h.call fun t _ _ =>
    .of_small t.opcode h.ready.holds.engine.wide.1 h.ready.small

end BtcLean.Impl.ISA.RV64.Loop
