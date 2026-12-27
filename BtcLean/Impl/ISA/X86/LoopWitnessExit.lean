import BtcLean.Impl.ISA.LoopProgramRule
import BtcLean.Impl.ISA.X86.LoopLast
import BtcLean.Impl.ISA.X86.WitnessTurnBegins

/-!
  # From the start of the last script to the return of btcd's loop on x86-64

  The last script is a witness script or a tapscript. The loop runs it, or skips it if it
  is empty. Then it asks for exactly one true item.

  Checked claims:
  * The loop returns nil if and only if the rule for the last script accepts.
  * The final check of a spend with a version-zero program asks for exactly one true item.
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
  {J : Word → Prop} {ex : List (Word × Nat)} {ver : Script.SigVersion}
  {c : Script.SignatureChecker} {weight : Int} {extra : (Word → Prop) → Memory → Prop}
  {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
    (∀ x, I x → J x ∧ heap x = m x) → extra J heap}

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

/-- The rule for a list with one script, as a run of that script. -/
theorem clean_last (ctx : Script.Context) (script : List UInt8) (stack : List (List UInt8)) :
    Clean ((run { ctx with script := script } script (.initial stack 0)).map (·.stack)) ↔
      Clean (evalList ctx [script] stack) := by
  rw [evalList]
  cases run { ctx with script := script } script (.initial stack 0) <;> exact Iff.rfl

/-- The loop runs the last script of the list and returns the verdict of the rule. The memory
was `m` at the end of the script before. The list of changes has the two fields of the record
of the script path. -/
theorem _root_.BtcLean.Impl.ISA.X86.WitnessTurn.Goes.exits
    (h : Goes j (j.last ver c extra steady new text room script) w
      (w.start J (rest.map Item.bytes) weight spare) link ex script rest m t)
    (ready : Ready (j.under 256) w m)
    (spent : GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m t.mem)
    (frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap t.mem)
    (weaker : ∀ I m, extra I m → j.extra I m)
    (N : script ≠ [] → StepNeeds (j.last ver c extra steady new text room script) lib d)
    (T : TurnCode j lib e) (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H e I m)
    (kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3)
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (keep : 2 * j.H.charge 24 ≤ spare)
    (left : j.H.charge 24 ≤ j.H.room t.mem)
    (rules : ∀ out, (∀ x, w.I x ∨ J x → out x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → out x = t.mem x) →
      FinalCheck.Rules j.p j.pl.vm out true true) :
    Served j.p lib (Over j w link (ex ++ tapWords j.pl.tap ver)
      (Clean ((run { j.ctx with script := script, sigVersion := ver, checker := c } script
        (.initial (rest.map Item.bytes) weight)).map (·.stack))) m) t := by
  have before : GoSpent j.H w.a.sp ((ex ++ tapWords j.pl.tap ver) ++ stretchWords j w) cost m
      t.mem :=
    spent.wider (fun _ mem => (List.mem_append.mp mem).elim
      (fun mem => List.mem_append_left _ (List.mem_append_left _ mem))
      fun mem => List.mem_append_right _ (turn_stretch mem)) le_rfl
  have frame1 := frame.rebase
  rcases h with ⟨none, halted⟩ | ⟨some, round⟩
  · refine (halted.leaves (clean := true) T C top ?_ canonical left fun out one two =>
      rules out (fun x mem => one x (frame1.safe x mem) (frame1.off x mem)) two).mono fun u L => ?_
    · have := T.deep
      have : j.need + 256 ≤ w.a.depth := ready.area.1
      omega
    refine (L.over.congr ?_).widen fun q mem => List.mem_append_left _ mem
    rw [none, Script.Interpreter.run_nil]
    exact Iff.rfl
  have small : j.pl.count ≤ 3 := by omega
  refine (last_runs (clean := true) (j := j.last ver c extra steady new text room script)
    (w := w.start J (rest.map Item.bytes) weight spare) (N some)
    ⟨fun I m h => T.code I m (weaker I m h), fun I m h => T.loop I m (weaker I m h),
      fun I m h => T.clear I m (weaker I m h), fun I m h => T.error I m (weaker I m h), T.deep⟩
    (fun I m h => C I m (weaker I m h)) rfl (by change j.pl.count + 1 < 2 ^ 61; omega)
    (kind.imp (fun two => ⟨two.1, .inr fun I m h => two.2 I m (weaker I m h)⟩)
      fun three => Nat.le_of_eq three.symm)
    (fun I m h => version I m (weaker I m h)) top canonical keep
    (List.length_pos_iff.mpr some) rules round.approach).mono fun u L => ?_
  obtain ⟨more, then_⟩ := L.spent
  have wide : GoSpent j.H w.a.sp ((ex ++ tapWords j.pl.tap ver) ++ wholeWords j w) more t.mem
      u.mem :=
    GoSpent.wider then_ (fun q one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact List.mem_append_right _ (.head _)
      rcases List.mem_append.mp one with one | one
      · exact List.mem_append_right _ (.tail _ (List.mem_append_left _ one))
      exact (cells_next (j := j) (ctx := (j.last ver c extra steady new text room script).ctx)
        ⟨rfl, rfl, rfl, rfl⟩ one).elim
          (fun one => List.mem_append_right _ (.tail _ (List.mem_append_right _ one)))
          fun one => List.mem_append_left _ (List.mem_append_right _ one)) le_rfl
  refine Over.after ⟨L.run, L.verdict.trans ?_, _, wide⟩ before
  change (∃ st, run { j.ctx with script := script, sigVersion := ver, checker := c }
    (script.drop 0) (.initial (rest.map Item.bytes) weight) = .ok st ∧ _) ↔ _
  rw [List.drop_zero]
  cases run { j.ctx with script := script, sigVersion := ver, checker := c } script
    (.initial (rest.map Item.bytes) weight) with
  | error e => exact ⟨nofun, False.elim⟩
  | ok st => exact ⟨fun ⟨_, eq, good⟩ => Except.ok.inj eq ▸ good, fun good => ⟨_, rfl, good⟩⟩

end BtcLean.Impl.ISA.X86.Loop
