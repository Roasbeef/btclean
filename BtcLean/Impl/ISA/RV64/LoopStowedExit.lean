import BtcLean.Impl.ISA.GoSpentPast
import BtcLean.Impl.ISA.LoopProgramRule
import BtcLean.Impl.ISA.RV64.LoopFollows
import BtcLean.Impl.ISA.RV64.LoopPressedRound
import BtcLean.Impl.ISA.RV64.LoopWitnessExit

/-!
  # From a witness script with more than 1,000 items to the return of btcd's loop on RV64

  The Script rule limits the stack after each opcode, but not at the start of a script. If the
  first opcode adds an item, then the script fails. Else the table of the main stack has room for
  this opcode, and after it the stack is within the limit.

  Checked claims:
  * The loop returns nil if and only if the rule for the witness script accepts.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion Token)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m mid : Memory} {link arr text main : Word}
  {cap rows cost spare e depth fee d rate : Nat} {J : Word → Prop} {script : List UInt8}
  {rest : List Item} {S : Scripts} {t u : State} {ex : List (Word × Nat)} {good : Prop}

/-- The end of the last script on another table needs no more than the end of the script
before. -/
theorem EndNeeds.moved (N : EndNeeds j lib S) (few : j.pl.count ≤ 3) :
    EndNeeds (movedJob j arr text cap script main rows) lib S where
  code := N.code
  loop := N.loop
  clear := N.clear
  box u m h := ⟨(N.box u m h).jump, (N.box u m h).conv, (N.box u m h).type, (N.box u m h).box⟩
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

/-- The return of the loop with the other table is a return of the loop. -/
theorem Over.unmoved
    (L : Over (movedJob j arr text cap script main rows)
      (w.start J (rest.map Item.bytes) 0 spare) link ((j.pl.vm + 288, 24) :: stretchWords
        (movedJob j arr text cap script main rows) (w.start J (rest.map Item.bytes) 0 spare))
      good mid u)
    (before : GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m mid)
    (fresh : ∀ x, Hits (main, 24 * rows) x →
      ¬j.H.live m x ∨ Hits (j.pl.main, 24 * j.pl.rows) x) :
    Over j w link ((j.pl.vm + 288, 24) :: (ex ++ stretchWords j w)) good m u := by
  obtain ⟨cost1, spent⟩ := L.spent
  refine ⟨L.pc, L.stack, L.thread, L.verdict, _, (before.wider (fun r mem => ?_) le_rfl).past spent
    fun r mem x hit => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact .tail _ (List.mem_append_left _ mem)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (List.mem_append_right _ (turn_stretch mem))
  have have_ {q : Word × Nat} (one : q ∈ stretchWords j w) (hit : Hits q x) :
      ¬j.H.live m x ∨ ∃ q ∈ (j.pl.vm + 288, 24) :: (ex ++ stretchWords j w), Hits q x :=
    .inr ⟨q, .tail _ (List.mem_append_right _ one), hit⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr ⟨_, .head _, hit⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact have_ (List.mem_append_left _ mem) hit
  rcases moved_cells (j := j.witness arr text cap script) mem with mem | rfl
  · exact have_ (List.mem_append_right _ (rest_cells (j := j) mem)) hit
  · exact (fresh x hit).elim .inl fun old =>
      have_ (List.mem_append_right _ (List.mem_of_getElem? (i := 5) rfl)) old

/-- The loop runs a script that starts with more than 1,000 items and returns the verdict of the
rule. The memory was `m` at the end of the script before. -/
theorem Proceeds.exits
    (H : Proceeds j (movedJob j arr text cap script main rows) w
      (w.start J (rest.map Item.bytes) 0 spare) link ex script rest cost m t)
    (N : LongNeeds j lib e depth fee d rate) (T : EndNeeds j lib S)
    (h : Ready (j.under 256) w m) (E : Extra j w ex m) (F : Freed j w)
    (lined : arr.toNat % 8 = 0) (small : script.length ≤ 10000)
    (kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (top : 48 ≤ w.a.top) (keep : 3 * j.H.charge 24 ≤ spare)
    (left : j.fee + (2 * rows + 1) * rate + j.H.charge 24 ≤ j.H.room t.mem)
    (fits : rest.length ≤ rows)
    (fresh : ∀ x, Hits (main, 24 * rows) x →
      ¬j.H.live m x ∨ Hits (j.pl.main, 24 * j.pl.rows) x) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: (ex ++ stretchWords j w))
      (Clean (evalList (segwit j.ctx) [script] (rest.map Item.bytes))) m) t := by
  have few : j.pl.count ≤ 3 := by omega
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  have need := T.deep
  obtain ⟨total, room, out⟩ := H
  change spare ≤ _ at room
  have old : Primed (j.under 256) w m := h.toPrimed
  have e : Engine j.p w.I j.ctx j.pl m := old.holds.engine
  obtain ⟨same, -, -, fields⟩ := old.spread_header E F.guard total
  have first : ∀ x, Hits (j.pl.vm, 128) x → headless j.pl.vm w.I x := fun x hit => by
    obtain ⟨o, lt, rfl⟩ := hit.offset
    refine ⟨(e.fixed (j.pl.vm, 128) (.head _)).2 o lt, ?_⟩
    have := field_apart e.read.1 0 128 288 24 (by decide) (by decide)
    rw [show j.pl.vm + BitVec.ofNat 64 0 = j.pl.vm from BitVec.add_zero _] at this
    exact this _ hit
  rcases out with ⟨none, resting⟩ | ⟨some', call, packed⟩
  · refine (resting.leaves (clean := true) T.loop (fun v m => N.check v m main rows) top (by omega)
      (by change j.H.charge 24 + j.H.charge 24 ≤ j.H.room t.mem; omega)
      fun heap one two => rules_first (j := j) (w := w) e
        (fun x hit => (one x (first x hit).1).trans (same x (first x hit)))
        (fun x hit => (two x hit).trans (fields x hit)) mode).mono fun u L => ?_
    obtain ⟨more, then_⟩ := L.spent
    have eq := clean_last (segwit j.ctx) [] (rest.map Item.bytes)
    rw [Script.Interpreter.run_nil] at eq
    rw [none]
    refine ⟨L.pc, L.stack, L.thread, L.verdict.trans eq, _,
      (total.wider (fun r mem => ?_) le_rfl).trans (then_.wider (fun r mem => ?_) le_rfl)⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact .tail _ (List.mem_append_left _ mem)
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact .tail _ (List.mem_append_right _ (turn_stretch mem))
    · obtain rfl := List.mem_singleton.mp mem
      exact .tail _ (List.mem_append_right _ (turn_stretch
        (List.mem_of_getElem? (i := 3) rfl)))
  have lt : 0 < script.length := List.length_pos_iff.mpr some'
  have steps := N.steps arr text cap script main rows lined small
  have T' : EndNeeds (movedJob j arr text cap script main rows) lib S := T.moved few
  refine Served.mono (post := Over (movedJob j arr text cap script main rows)
    (w.start J (rest.map Item.bytes) 0 spare) link ((j.pl.vm + 288, 24) :: stretchWords
      (movedJob j arr text cap script main rows) (w.start J (rest.map Item.bytes) 0 spare))
    (Clean ((run { segwit j.ctx with script := script } script
      (.initial (rest.map Item.bytes) 0)).map (·.stack))) t.mem) ?_ fun u L =>
        (L.unmoved total fresh).wider (fun _ => id) (clean_last (segwit j.ctx) script _)
  by_cases grows : ∃ x tail, Token.read script[0] (script.drop 1) = some (x, tail) ∧
      adds x.opcode ≠ 0
  · obtain ⟨x, tail, read, one⟩ := grows
    refine (pressed_round steps N.error (N.presses arr text cap script main rows) T'.loop
      (by change 40 ≤ w.a.top; omega) call packed one
      (show SigVersion.witnessV0 ≠ .tapscript by decide) left lt read).mono
      fun u ⟨⟨err, bad⟩, L⟩ => L.wider (fun _ => id) (iff_of_false id ?_)
    change run { segwit j.ctx with script := script } script (.initial (rest.map Item.bytes) 0) =
      .error err at bad
    rw [bad]
    exact id
  refine (last_exits_from (w := w.start J (rest.map Item.bytes) 0 spare) steps T'
    (fun v m => N.check v m main rows) top rfl
    (kind.imp (fun two => ⟨two.1, two.2⟩) fun three => Nat.le_of_eq three.symm) lt keep
    (fun heap one two => rules_first (j := j) (w := w) (m := m) e
      (fun x hit => (one x (.inl (first x hit).1)).trans (same x (first x hit)))
      (fun x hit => (two x hit).trans (fields x hit)) mode) call fun x tail read => ?_).mono
    fun u L => L.wider (fun _ => .tail _) Iff.rfl
  have none : adds x.opcode = 0 := by
    by_contra one
    exact grows ⟨x, tail, read, one⟩
  refine ⟨?_, .inr (by simp [Turn.start, Script.ExecState.initial])⟩
  rw [none]
  simpa [Turn.start, Script.ExecState.initial, Job.moved] using fits

end BtcLean.Impl.ISA.RV64.Loop
