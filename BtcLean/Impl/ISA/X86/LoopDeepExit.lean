import BtcLean.Impl.ISA.X86.LoopPressedRound
import BtcLean.Impl.ISA.X86.LoopWitnessExit
import BtcLean.Impl.ISA.X86.WitnessTurnFollows

/-!
  # From a witness script with more than 1,000 items to the return of btcd's loop on x86-64

  The Script rule limits the stack after each opcode, but not at the start of a script. If the
  first opcode adds an item, then the script fails. Else the table of the main stack has room for
  this opcode, and after it the stack is within the limit.

  Checked claims:
  * The loop returns nil if and only if the rule for the witness script accepts.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.WitnessTurn (Follows View entryRow movedJob)
open BtcLean.Script (Token)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {v : View} {m mid : Memory}
  {link new text table : Word} {t q : State} {d e cost room cap spare bulk : Nat}
  {script : List UInt8} {rest : List Item} {ex more : List (Word × Nat)} {good : Prop}

/-- Changes after others, in ranges that were free before or that the others already have. -/
theorem _root_.BtcLean.Impl.ISA.GoSpent.past {H : GoHeap} {sp : Word} {qs rs : List (Word × Nat)}
    {one two : Nat} {heap out : Memory} (first : GoSpent H sp qs one m heap)
    (second : GoSpent H sp rs two heap out)
    (sub : ∀ r ∈ rs, ∀ x, Hits r x → ¬H.live m x ∨ ∃ q ∈ qs, Hits q x) :
    GoSpent H sp qs (one + two) m out := by
  refine ⟨first.grown.trans second.grown, fun x safe away => ?_⟩
  refine (second.kept x (safe.grown first.grown) fun r mem => ?_).trans (first.kept x safe away)
  by_contra! inside
  rcases sub r mem x inside with free | ⟨q, one, hit⟩
  · exact free safe.live
  · exact Nat.not_lt.mpr (away q one) hit

/-- The return of the loop with the other table is a return of the loop. -/
theorem Over.unmoved (L : Over (movedJob j new text room script table cap)
      (w.start (entryRow new v) (rest.map Item.bytes) 0 spare) link more good mid q)
    (before : GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m mid)
    (sub : ∀ r ∈ more, r = (j.pl.vm + 288, 24))
    (fresh : ∀ x, Hits (table, 24 * cap) x →
      ¬j.H.live m x ∨ Hits (j.pl.main, 24 * j.pl.rows) x) :
    Over j w link ((j.pl.vm + 288, 24) :: ex) good m q := by
  obtain ⟨cost1, spent⟩ := L.spent
  refine ⟨L.run, L.verdict, _, (before.wider (fun r mem => ?_) le_rfl).past spent
    fun r mem x hit => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact .tail _ (List.mem_append_left _ mem)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (List.mem_append_right _ (.tail _ (turn_words mem)))
  have have_ {q : Word × Nat} (one : q ∈ (w.a.sp, 24) :: stretchWords j w) (hit : Hits q x) :
      ¬j.H.live m x ∨ ∃ q ∈ (j.pl.vm + 288, 24) :: ex ++ wholeWords j w, Hits q x :=
    .inr ⟨q, List.mem_append_right _ one, hit⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr ⟨_, .head _, sub r mem ▸ hit⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact have_ (.head _) hit
  rcases List.mem_append.mp mem with mem | mem
  · exact have_ (.tail _ (List.mem_append_left _ mem)) hit
  rcases moved_cells (j := j.witness new text room script) mem with mem | rfl
  · exact have_ (.tail _ (List.mem_append_right _ (rest_cells (j := j) mem))) hit
  · exact (fresh x hit).elim .inl fun old =>
      have_ (.tail _ (List.mem_append_right _ (List.mem_of_getElem? (i := 5) rfl))) old

/-- The loop runs a script that starts with more than 1,000 items and returns the verdict of the
rule. The memory was `m` at the end of the script before. -/
theorem _root_.BtcLean.Impl.ISA.X86.WitnessTurn.Follows.exits
    (F : Follows j (movedJob j new text room script table cap) w
      (w.start (entryRow new v) (rest.map Item.bytes) 0 spare) link ex script rest cost m t)
    (N : script ≠ [] → StepNeeds (movedJob j new text room script table cap) lib d)
    (P : Pressing (movedJob j new text room script table cap) lib bulk)
    (T : TurnCode j lib e) (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H e I m)
    (kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3)
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0)
    (h : Ready (j.under 256) w m) (E : Extra j w ex m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (keep : 2 * j.H.charge 24 ≤ spare) (left : bulk + j.H.charge 24 ≤ j.H.room t.mem)
    (fits : rest.length ≤ cap)
    (fresh : ∀ x, Hits (table, 24 * cap) x →
      ¬j.H.live m x ∨ Hits (j.pl.main, 24 * j.pl.rows) x) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: ex)
      (Clean (evalList (segwit j.ctx) [script] (rest.map Item.bytes))) m) t := by
  have small : j.pl.count ≤ 3 := by omega
  have T' : TurnCode (movedJob j new text room script table cap) lib e :=
    ⟨T.code, T.loop, T.clear, T.error, T.deep⟩
  have depth : j.need + 256 ≤ w.a.depth := h.area.1
  have still {heap : Memory} (spent : GoSpent j.H w.a.sp
      (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m heap) :
      j.pl.tap = 0 ∧ readLE heap (j.pl.vm + 392) 8 ≠ 0 ∧ readLE heap (j.pl.vm + 384) 8 = 0 := by
    have fields := (h.spread_header E guard spent).2.2.2
    have fits := (h.holds.engine.read.field 384 48 (by decide)).1
    have two := read_part fields fits (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at two
    exact ⟨mode.1, two.trans_ne mode.2.1, (read_first fields fits (by decide)).trans mode.2.2⟩
  obtain ⟨total, F⟩ := F
  rcases F with ⟨none, mid, before, halted⟩ | ⟨some, call, back, kept, packed⟩
  · obtain ⟨same, frame⟩ := halted.kept
    obtain ⟨_, spent⟩ := halted.spent
    obtain ⟨-, -, -, fields⟩ := halted.primed.spread halted.free spent
    refine (halted.leaves (clean := true) T' C top ?_ canonical ?_ fun out one two =>
      rules_clean halted.primed.holds.engine
        (fun x mem => (one x (frame.safe x mem) (frame.off x mem)).trans (same x mem))
        (fun x mem => (two x mem).trans (fields x mem)) (still before)).mono fun u L => ?_
    · have := T.deep
      change 232 + e ≤ w.a.depth ∧ 296 ≤ w.a.depth
      omega
    · change j.H.charge 24 ≤ j.H.room t.mem
      omega
    have eq := clean_last (segwit j.ctx) [] (rest.map Item.bytes)
    rw [Script.Interpreter.run_nil] at eq
    rw [none]
    exact (L.over.unmoved before nofun fresh).congr eq
  have lt : 0 < script.length := List.length_pos_iff.mpr some
  refine Served.mono (post := Over (movedJob j new text room script table cap)
    (w.start (entryRow new v) (rest.map Item.bytes) 0 spare) link [(j.pl.vm + 288, 24)]
    (Clean ((run { segwit j.ctx with script := script } script
      (.initial (rest.map Item.bytes) 0)).map (·.stack))) t.mem) ?_ fun u L =>
        (L.unmoved total (fun r mem => List.mem_singleton.mp mem) fresh).congr
          (clean_last (segwit j.ctx) script _)
  by_cases grows : ∃ x tail, Token.read script[0] (script.drop 1) = Option.some (x, tail) ∧
      adds x.opcode ≠ 0
  · obtain ⟨x, tail, read, one⟩ := grows
    refine (pressed_round (N some) P T'.loop (by change 48 ≤ w.a.top; omega) canonical call back
      kept packed one left lt read).mono fun u ⟨⟨err, bad⟩, L⟩ => L.congr (iff_of_false id ?_)
    change run { segwit j.ctx with script := script } script (.initial (rest.map Item.bytes) 0) =
      .error err at bad
    rw [bad]
    exact id
  refine (last_runs (clean := true)
    (w := w.start (entryRow new v) (rest.map Item.bytes) 0 spare) (N some) T' C rfl
    (by change j.pl.count + 1 < 2 ^ 61; omega)
    (kind.imp (fun two => ⟨two.1, .inr two.2⟩) fun three => Nat.le_of_eq three.symm) version top
    canonical keep lt
    (fun out one two => rules_clean call.primed.holds.engine one two (still total))
    ⟨call, back, kept, fun lt x tail read => ?_⟩).mono fun u L =>
      (L.widen (more := [(j.pl.vm + 288, 24)]) nofun).congr ?_
  · have none : adds x.opcode = 0 := by
      by_contra one
      exact grows ⟨x, tail, read, one⟩
    refine ⟨?_, .inr (by simp [Turn.start, Script.ExecState.initial])⟩
    rw [none]
    simpa [Turn.start, Script.ExecState.initial, Job.moved] using fits
  change (∃ st, run { segwit j.ctx with script := script } script
    (.initial (rest.map Item.bytes) 0) = .ok st ∧ _) ↔ _
  cases run { segwit j.ctx with script := script } script (.initial (rest.map Item.bytes) 0) with
  | error e => exact ⟨nofun, False.elim⟩
  | ok st => exact ⟨fun ⟨_, eq, good⟩ => Except.ok.inj eq ▸ good, fun good => ⟨_, rfl, good⟩⟩

end BtcLean.Impl.ISA.X86.Loop
