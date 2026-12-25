import BtcLean.Impl.ISA.LoopProgramRule
import BtcLean.Impl.ISA.X86.LoopOver
import BtcLean.Impl.ISA.X86.LoopSettled
import BtcLean.Impl.ISA.X86.WitnessTurnBegins

/-!
  # From the start of the witness script to the return of btcd's loop on x86-64

  The loop runs the witness script, or skips it if it is empty. Then it asks for exactly
  one true item.

  Checked claims:
  * The loop returns nil if and only if the rule for the witness script accepts.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessTurn (Goes)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link new text : Word}
  {s t : State} {d e cost room spare : Nat} {script : List UInt8} {rest : List Item}
  {J : Word → Prop}

/-- The final check of a spend with a version-zero program. -/
theorem rules_clean (h : Engine j.p w.I j.ctx j.pl m) (same : ∀ x, w.I x → heap x = m x)
    (fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0) :
    FinalCheck.Rules j.p j.pl.vm heap true true := by
  have part (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part fields (h.read.field 384 48 (by decide)).1 fits
  have flags : readLE heap j.pl.vm 4 = readLE m j.pl.vm 4 :=
    read_first (n := 128) (fun x hit => by
      obtain ⟨o, lt, rfl⟩ := hit.offset
      exact same _ ((h.fixed (j.pl.vm, 128) (.head _)).2 o lt))
      (by have := h.read.1; omega) (by decide)
  refine ⟨?_, rfl, fun none => mode.2.1 ((part 8 (by decide)).symm.trans none),
    .inl ⟨(part 40 (by decide)).trans (h.tap.trans mode.1), (part 0 (by decide)).trans mode.2.2⟩⟩
  rw [flags, h.flags]
  cases j.ctx.flags
  decide +revert +kernel

/-- The loop runs the witness script, which is the last one of the list, and returns. -/
theorem last_exits (N : StepNeeds j lib d) (T : TurnCode j lib e)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H e I m)
    (last : j.pl.count = j.pl.index + 1) (few : j.pl.count < 2 ^ 61)
    (kind : (j.pl.index = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      3 ≤ j.pl.index)
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (rich : 2 * j.H.charge 24 ≤ w.spare)
    (lt : w.pos < j.ctx.script.length)
    (mode : j.pl.tap = 0 ∧ readLE s.mem (j.pl.vm + 392) 8 ≠ 0 ∧
      readLE s.mem (j.pl.vm + 384) 8 = 0) (h : Round j w link s) :
    Served j.p lib (Over j w link
      (Clean ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  refine (runs_out N T top (by omega) canonical lt h).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (broke.over (by rw [bad]; exact id))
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
    (kind.elim (fun two => .inr (.inr (.inl ⟨two.1, .inr (two.2 _ _ ready1.extra)⟩)))
      fun more => .inr (.inr (.inr more)))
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
  refine (halted.leaves (clean := true) T C top ?_ canonical (by omega) fun heap one two =>
    rules_clean ready1.holds.engine (fun x mem => (one x mem).trans (halted.kept.1 x mem))
      (fun x mem => (two x mem).trans (others x mem))
      ⟨mode.1, by rw [program]; exact mode.2.1, number.trans mode.2.2⟩).mono fun v L => ?_
  · have := T.deep
    have : j.need + 256 ≤ w1.a.depth := ready1.area.1
    omega
  refine (L.over.congr ?_).back went
  rw [result, ← eq]
  exact Iff.rfl

/-- The loop runs the witness script and returns the verdict of the rule. The memory was
`m` at the end of the script before. -/
theorem _root_.BtcLean.Impl.ISA.X86.WitnessTurn.Goes.exits
    (h : Goes j w link J new text room script rest spare m t) (ready : Ready (j.under 256) w m)
    (spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem)
    (N : script ≠ [] → StepNeeds (j.witness new text room script) lib d) (T : TurnCode j lib e)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H e I m) (two : j.pl.count = 2)
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (keep : 2 * j.H.charge 24 ≤ spare)
    (left : j.H.charge 24 ≤ j.H.room t.mem)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0) :
    Served j.p lib (Over j w link
      (Clean (evalList (segwit j.ctx) [script] (rest.map Item.bytes))) m) t := by
  have before := turn_spent (w := w) spent
  have others := (ready.turn_kept spent).2
  rcases h with ⟨none, halted⟩ | ⟨some, round⟩
  · refine (halted.leaves (clean := true) T C top ?_ canonical left fun heap one two =>
      rules_clean ready.holds.engine (fun x mem => (one x mem).trans (halted.kept.1 x mem))
        (fun x mem => (two x mem).trans (others x mem)) mode).mono fun u L => L.over.congr ?_
    · have := T.deep
      have : j.need + 256 ≤ w.a.depth := ready.area.1
      omega
    rw [none, evalList, Script.Interpreter.run_nil]
    exact Iff.rfl
  have part (off : Nat) (fits : off + 8 ≤ 48) :
      readLE t.mem (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part others (ready.holds.engine.read.field 384 48 (by decide)).1 fits
  refine (last_exits (j := j.witness new text room script)
    (w := w.start J (rest.map Item.bytes) 0 spare) (N some)
    ⟨T.code, T.loop, T.clear, T.error, T.deep⟩ C rfl
    (by change j.pl.count + 1 < 2 ^ 61; omega) (.inl ⟨two, mark⟩) version top canonical keep
    (List.length_pos_iff.mpr some)
    ⟨mode.1, fun none => mode.2.1 ((part 8 (by decide)).symm.trans none),
      (part 0 (by decide)).trans mode.2.2⟩ round).mono fun u L => ?_
  obtain ⟨more, then_⟩ := L.spent
  have wide : GoSpent j.H w.a.sp (wholeWords j w) more t.mem u.mem :=
    GoSpent.wider then_ (fun q one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact .head _
      refine .tail _ ((List.mem_append.mp one).elim (List.mem_append_left _) fun one =>
        List.mem_append_right _ ?_)
      exact (cells_next (j := j) (ctx := (j.witness new text room script).ctx)
        ⟨rfl, rfl, rfl⟩ one).resolve_right nofun) le_rfl
  refine Over.after ⟨L.run, L.verdict.trans ?_, _, wide⟩ before
  rw [evalList]
  change Clean ((run (j.witness new text room script).ctx (script.drop 0) _).map _) ↔ _
  rw [List.drop_zero]
  change Clean ((run { segwit j.ctx with script := script } script
    (.initial (rest.map Item.bytes) 0)).map _) ↔ _
  cases run { segwit j.ctx with script := script } script (.initial (rest.map Item.bytes) 0) <;>
    exact Iff.rfl

end BtcLean.Impl.ISA.X86.Loop
