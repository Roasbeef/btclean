import BtcLean.Impl.ISA.LoopProgramRule
import BtcLean.Impl.ISA.X86.LoopLast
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
  {J : Word → Prop} {ex : List (Word × Nat)}

/-- The final check of a spend with a version-zero program. -/
theorem rules_clean {I : Word → Prop} (h : Engine j.p I j.ctx j.pl m)
    (same : ∀ x, I x → heap x = m x)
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
    Served j.p lib (Over j w link []
      (Clean ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  refine (last_runs (clean := true) N T C last few (kind.imp_left fun two => ⟨two.1, .inr two.2⟩)
    version top canonical rich lt (fun _ _ _ e program number same fields => rules_clean e same
      fields ⟨mode.1, by rw [program]; exact mode.2.1, number.trans mode.2.2⟩) h).mono
    fun t L => L.congr ?_
  cases run j.ctx (j.ctx.script.drop w.pos) w.st with
  | error e => exact ⟨nofun, False.elim⟩
  | ok st => exact ⟨fun ⟨_, eq, good⟩ => Except.ok.inj eq ▸ good, fun good => ⟨_, rfl, good⟩⟩

/-- The loop runs the witness script and returns the verdict of the rule. The memory was
`m` at the end of the script before. -/
theorem _root_.BtcLean.Impl.ISA.X86.WitnessTurn.Goes.exits
    (h : Goes j w link ex J new text room script rest spare m t) (ready : Ready (j.under 256) w m)
    (free : Extra j w ex m) (spent : GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m t.mem)
    (N : script ≠ [] → StepNeeds (j.witness new text room script) lib d) (T : TurnCode j lib e)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H e I m)
    (kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3)
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (keep : 2 * j.H.charge 24 ≤ spare)
    (left : j.H.charge 24 ≤ j.H.room t.mem)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0) :
    Served j.p lib (Over j w link ex
      (Clean (evalList (segwit j.ctx) [script] (rest.map Item.bytes))) m) t := by
  have before : GoSpent j.H w.a.sp (ex ++ stretchWords j w) cost m t.mem :=
    spent.wider (fun _ mem => (List.mem_append.mp mem).elim (List.mem_append_left _)
      fun mem => List.mem_append_right _ (turn_stretch mem)) le_rfl
  have others := (ready.spread free spent).2.2.2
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
    (by change j.pl.count + 1 < 2 ^ 61; omega) (kind.imp_right fun three => Nat.le_of_eq three.symm)
    version top canonical keep
    (List.length_pos_iff.mpr some)
    ⟨mode.1, fun none => mode.2.1 ((part 8 (by decide)).symm.trans none),
      (part 0 (by decide)).trans mode.2.2⟩ round).mono fun u L => ?_
  obtain ⟨more, then_⟩ := L.spent
  have wide : GoSpent j.H w.a.sp (ex ++ wholeWords j w) more t.mem u.mem :=
    GoSpent.wider then_ (fun q one => List.mem_append_right _ <| by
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
