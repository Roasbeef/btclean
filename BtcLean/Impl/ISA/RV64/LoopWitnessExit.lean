import BtcLean.Impl.ISA.RV64.LoopBegins
import BtcLean.Impl.ISA.RV64.LoopLast

/-!
  # From the start of the witness script to the return of btcd's loop on RV64

  The loop runs the witness script, or skips it if it is empty. Then it asks for exactly
  one true item.

  Checked claims:
  * The loop returns nil if and only if the rule for the witness script accepts.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (Context)
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {link arr text : Word}
  {cap cost size spare : Nat} {S : Scripts} {J : Word → Prop} {script : List UInt8}
  {rest : List Item} {t : State}

/-- The end of the witness script needs no more than the end of the script before. -/
theorem EndNeeds.witness (N : EndNeeds j lib S) (few : j.pl.count ≤ 3) :
    EndNeeds (j.witness arr text size script) lib S where
  code := N.code
  loop := N.loop
  clear := N.clear
  box := N.box
  deep := N.deep
  few := by change j.pl.count + 1 < 2 ^ 61; omega
  version := N.version
  entry _ _ _ i lt more := by
    change i < j.pl.count + 1 at lt
    change j.pl.count < i at more
    omega
  parsed i lt more := by
    change i < j.pl.count + 1 at lt
    change j.pl.count < i at more
    omega

/-- The rules of SegWit for the script of a version-zero program. -/
def segwit (ctx : Context) : Context := { ctx with sigVersion := .witnessV0 }

/-- The loop runs the witness script and returns the verdict of the rule. -/
theorem Begun.exits (h : Begun j w link J arr text size script rest spare t)
    (ready : Ready (j.under 256) w m) (E : Extra j w (spareRows j.pl cap) m)
    (spent : GoSpent j.H w.a.sp (spareRows j.pl cap ++ turnWords j.pl) cost m t.mem)
    (N : script ≠ [] → StepNeeds (j.witness arr text size script) lib) (T : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib) (top : 48 ≤ w.a.top)
    (kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3)
    (keep : 3 * j.H.charge 24 ≤ spare)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0) :
    Served j.p lib (Over j w link (spareRows j.pl cap ++ stretchWords j w)
      (Clean (evalList (segwit j.ctx) [script] (rest.map Item.bytes))) m) t := by
  have few : j.pl.count ≤ 3 := by omega
  obtain ⟨same, _, _, fields⟩ := ready.spread E spent
  have before : GoSpent j.H w.a.sp (spareRows j.pl cap ++ stretchWords j w) cost m t.mem :=
    spent.wider (fun q one => (List.mem_append.mp one).elim (List.mem_append_left _)
      fun one => List.mem_append_right _ (turn_stretch one)) le_rfl
  rcases h with ⟨none, room, resting⟩ | ⟨some, round⟩
  · refine (resting.leaves (clean := true) T.loop C top ?_ (by omega)
      fun heap one two => ?_).mono fun u L => ?_
    · have := T.deep
      have : j.need + 256 ≤ w.a.depth := ready.area.1
      omega
    · exact rules_clean ready.holds.engine (fun x mem => (one x mem).trans (same x mem))
        (fun x mem => (two x mem).trans (fields x mem)) mode
    have full := L.after before fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact List.mem_append_right _ (turn_stretch (by simp [turnWords]))
    refine ⟨full.pc, full.stack, full.thread, full.verdict.trans ?_, full.spent⟩
    rw [none, evalList, Script.Interpreter.run_nil]
    exact Iff.rfl
  have part (off : Nat) (fits : off + 8 ≤ 48) :
      readLE t.mem (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part fields (ready.holds.engine.read.field 384 48 (by decide)).1 fits
  refine (last_exits (j := j.witness arr text size script)
    (w := w.start J (rest.map Item.bytes) 0 spare) (N some) (T.witness few) C top rfl
    (kind.imp_right fun three => Nat.le_of_eq three.symm) (List.length_pos_iff.mpr some) keep
    ⟨mode.1, fun none => mode.2.1 ((part 8 (by decide)).symm.trans none),
      (part 0 (by decide)).trans mode.2.2⟩ round).mono fun u L => ?_
  obtain ⟨more, then_⟩ := L.spent
  have wide : GoSpent j.H w.a.sp (spareRows j.pl cap ++ stretchWords j w) more t.mem u.mem :=
    GoSpent.wider then_ (fun q one => List.mem_append_right _ <| by
      refine (List.mem_append.mp one).elim (List.mem_append_left _) fun one =>
        List.mem_append_right _ ?_
      exact (cells_next (j := j) (ctx := (j.witness arr text size script).ctx)
        ⟨rfl, rfl, rfl⟩ one).resolve_right nofun) le_rfl
  refine ⟨L.pc, L.stack, L.thread, L.verdict.trans ?_, _, before.trans wide⟩
  rw [evalList]
  change Clean ((run (j.witness arr text size script).ctx (script.drop 0) _).map _) ↔ _
  rw [List.drop_zero]
  change Clean ((run { segwit j.ctx with script := script } script
    (.initial (rest.map Item.bytes) 0)).map _) ↔ _
  cases run { segwit j.ctx with script := script } script (.initial (rest.map Item.bytes) 0) <;>
    exact Iff.rfl

end BtcLean.Impl.ISA.RV64.Loop
