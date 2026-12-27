import BtcLean.Impl.ISA.RV64.LoopBegins
import BtcLean.Impl.ISA.RV64.LoopLast

/-!
  # From the start of the last script to the return of btcd's loop on RV64

  The loop runs the last script, or skips it if it is empty. Then it asks for exactly
  one true item.

  Checked claims:
  * The loop returns nil if and only if the last script runs without an error and leaves
    exactly one item, which is true.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {link arr text : Word}
  {cap cost size spare : Nat} {S : Scripts} {J : Word → Prop} {script : List UInt8}
  {rest : List Item} {t : State} {v : Script.SigVersion} {c : Script.SignatureChecker}
  {weight : Int} {extra : (Word → Prop) → Memory → Prop}
  {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
    (∀ x, I x → J x ∧ heap x = m x) → extra J heap}

/-- The rule for a list with one script, as a run of that script. -/
theorem clean_last (ctx : Script.Context) (script : List UInt8) (stack : List (List UInt8)) :
    Clean ((run { ctx with script := script } script (.initial stack 0)).map (·.stack)) ↔
      Clean (evalList ctx [script] stack) := by
  rw [evalList]
  cases run { ctx with script := script } script (.initial stack 0) <;> exact Iff.rfl

/-- The end of the last script needs no more than the end of the script before. -/
theorem EndNeeds.last (N : EndNeeds j lib S) (few : j.pl.count ≤ 3)
    (weaker : ∀ I m, extra I m → j.extra I m) :
    EndNeeds (j.last v c extra steady arr text size script) lib S where
  code I m h := N.code I m (weaker I m h)
  loop I m h := N.loop I m (weaker I m h)
  clear I m h := N.clear I m (weaker I m h)
  box u m h := N.box u m (weaker _ m h)
  deep := N.deep
  few := by change j.pl.count + 1 < 2 ^ 61; omega
  version I m h := N.version I m (weaker I m h)
  entry _ _ _ i lt more := by
    change i < j.pl.count + 1 at lt
    change j.pl.count < i at more
    omega
  parsed i lt more := by
    change i < j.pl.count + 1 at lt
    change j.pl.count < i at more
    omega

/-- The loop runs the last script and returns the verdict of the rule. The list of changes
has the two fields of the record of the script path. -/
theorem Begun.exits (h : Begun j (j.last v c extra steady arr text size script)
      (w.start J (rest.map Item.bytes) weight spare) link script rest t)
    (deep : j.need + 256 ≤ w.a.depth) (weaker : ∀ I m, extra I m → j.extra I m)
    (spent : GoSpent j.H w.a.sp (spareRows j.pl cap ++ turnWords j.pl) cost m t.mem)
    (N : script ≠ [] → StepNeeds (j.last v c extra steady arr text size script) lib)
    (T : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib) (top : 48 ≤ w.a.top)
    (kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3)
    (keep : 3 * j.H.charge 24 ≤ spare)
    (rules : ∀ heap, (∀ x, w.I x ∨ J x → heap x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = t.mem x) →
        FinalCheck.Rules j.p j.pl.vm 1 heap true) :
    Served j.p lib (Over j w link (spareRows j.pl cap ++ stretchWords j w ++
      tapWords j.pl.tap v) (Clean ((run { j.ctx with
        script := script, sigVersion := v, checker := c } script
          (.initial (rest.map Item.bytes) weight)).map (·.stack))) m) t := by
  have few : j.pl.count ≤ 3 := by omega
  have before : GoSpent j.H w.a.sp (spareRows j.pl cap ++ stretchWords j w ++
      tapWords j.pl.tap v) cost m t.mem :=
    spent.wider (fun q one => List.mem_append_left _ <| (List.mem_append.mp one).elim
      (List.mem_append_left _) fun one => List.mem_append_right _ (turn_stretch one)) le_rfl
  rcases h with ⟨none, room, resting⟩ | ⟨some, round⟩
  · change spare ≤ _ at room
    refine (resting.leaves (clean := true) T.loop C top ?_ (by omega)
      fun heap one two => rules heap one two).mono fun u L => ?_
    · have := T.deep
      change 208 ≤ w.a.depth
      omega
    obtain ⟨more, then_⟩ := L.spent
    refine ⟨L.pc, L.stack, L.thread, L.verdict.trans ?_, _, before.trans (GoSpent.wider then_
      (fun q mem => ?_) le_rfl)⟩
    · rw [none, Script.Interpreter.run_nil]
      exact Iff.rfl
    · obtain rfl := List.mem_singleton.mp mem
      exact List.mem_append_left _ (List.mem_append_right _ (turn_stretch (by simp [turnWords])))
  refine (last_exits (j := j.last v c extra steady arr text size script)
    (w := w.start J (rest.map Item.bytes) weight spare) (N some) (T.last few weaker)
    (fun u m h => C u m (weaker _ m h)) top rfl
    (kind.imp (fun two => ⟨two.1, fun I m h => two.2 I m (weaker I m h)⟩)
      fun three => Nat.le_of_eq three.symm) (List.length_pos_iff.mpr some) keep
    rules round).mono fun u L => ?_
  obtain ⟨more, then_⟩ := L.spent
  have wide : GoSpent j.H w.a.sp (spareRows j.pl cap ++ stretchWords j w ++ tapWords j.pl.tap v)
      more t.mem u.mem := GoSpent.wider then_ (fun q one => by
    rcases List.mem_append.mp one with one | one
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ one))
    · exact (cells_next (j := j) (ctx := (j.last v c extra steady arr text size script).ctx)
        ⟨rfl, rfl, rfl, rfl⟩ one).elim (fun one => List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_right _ one))) (List.mem_append_right _)) le_rfl
  exact ⟨L.pc, L.stack, L.thread, L.verdict, _, before.trans wide⟩

end BtcLean.Impl.ISA.RV64.Loop
