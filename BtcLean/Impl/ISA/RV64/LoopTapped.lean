import BtcLean.Impl.ISA.GoFrameLift
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.LoopRebuild
import BtcLean.Impl.ISA.LoopSpare
import BtcLean.Impl.ISA.RV64.ParseWrongFrame

/-!
  # The pointer to the Taproot data in btcd's loop on RV64

  For a Taproot spend verifyWitnessProgram stores a pointer to new data in the engine.
  No other part of the loop changes this word. So the rest of the run looks as if the
  word had been there before the call.

  Checked claims:
  * At the end of a script the loop is ready with any pointer in this word.
  * The changes of a call that stores the pointer are changes of the memory that
    already has it.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

/-- The same loop with a pointer to the Taproot data. -/
def Job.tapped (j : Job) (o : Word) : Job := { j with pl := { j.pl with tap := o } }

/-- The memory with this pointer in the engine. -/
def tapped (vm o : Word) (m : Memory) : Memory := storeLE 8 m (vm + 424) o

variable {j : Job} {w : Turn} {m heap out : Memory} {vm o x sp : Word} {cost cap n : Nat}
  {rs ex : List (Word × Nat)} {q : Word × Nat}

/-- Other bytes keep their values. -/
theorem tapped_away (away : ¬Hits (vm + 424, 8) x) : tapped vm o m x = m x :=
  storeLE_changes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_of_not_lt away

/-- A range apart from the word keeps its bytes. -/
theorem tapped_kept (away : Apart q (vm + 424, 8)) : ∀ x, Hits q x → tapped vm o m x = m x :=
  fun x hit => tapped_away (away x hit)

/-- The word itself. -/
theorem tapped_read : readLE (tapped vm o m) (vm + 424) 8 = o := Scan.read_eight _ _ _

/-- Two memories with the same pointer have the same bytes there. -/
theorem tapped_same (read : readLE out (vm + 424) 8 = o) (hit : Hits (vm + 424, 8) x) :
    out x = tapped vm o m x := by
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact RV64.ScriptHash.word_bytes (read.trans tapped_read.symm) i lt

/-- The word is no input, and the loop owns it. -/
theorem Ready.tap_own (h : Ready j w m) : GoOwned j.p j.H w.a w.I (j.pl.vm + 424) 8 m :=
  h.holds.still (j.pl.vm + 424, 8) (by simp [stillWords])

/-- The store takes nothing from the heap. -/
theorem Ready.tap_grown (h : Ready j w m) : j.H.Grown 0 m (tapped j.pl.vm o m) :=
  (GoSpent.store (rs := [(j.pl.vm + 424, 8)]) h.tap_own (.head _) storeLE_changes).grown

/-- A store to bytes of the routine can be undone without a loss for the heap. -/
theorem tapped_back {p : RV64.Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop}
    (own : GoOwned p H a I (vm + 424) 8 m) (other : Memory) :
    H.Grown 0 (tapped vm o other) other :=
  .plain fun _ mine => (tapped_away (Nat.not_lt.mpr (own.records mine))).symm

/-- It keeps the inputs. -/
theorem Ready.tap_inputs (h : Ready j w m) (mem : w.I x) : tapped j.pl.vm o heap x = heap x :=
  tapped_away (Nat.not_lt.mpr (h.tap_own.apart x mem))

/-- The changes of a call that stores the pointer, seen from the memory that has it. -/
theorem _root_.BtcLean.Impl.ISA.GoSpent.tapped {H : GoHeap}
    (s : GoSpent H sp (rs ++ [(vm + 424, 8)]) cost m out)
    (grown : H.Grown 0 (Loop.tapped vm o m) m) (read : readLE out (vm + 424) 8 = o) :
    GoSpent H sp rs cost (Loop.tapped vm o m) out where
  grown := by simpa using grown.trans s.grown
  kept x safe off := by
    by_cases hit : Hits (vm + 424, 8) x
    · exact tapped_same read hit
    · rw [tapped_away hit]
      refine s.kept x (safe.grown grown) fun r mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · exact off r mem
      · obtain rfl := List.mem_singleton.mp mem
        exact Nat.le_of_not_lt hit

/-- The words that the loop owns, apart from this one. -/
theorem Ready.tap_apart (h : Ready j w m)
    (mem : q ∈ cells j.pl w.conds w.room j.ctx.sigVersion) : Apart q (j.pl.vm + 424, 8) :=
  (h.holds.clear (j.pl.vm + 424, 8) (by simp [stillWords]) q mem).symm

/-- A field of the engine beside this word. -/
theorem Ready.tap_field (h : Ready j w m) {off k : Nat} (fits : off + k ≤ 440)
    (away : off + k ≤ 424 ∨ 432 ≤ off) :
    readLE (tapped j.pl.vm o heap) (j.pl.vm + word off) k = readLE heap (j.pl.vm + word off) k := by
  have small := h.holds.engine.read.1
  have := read_part (tapped_kept (o := o) (m := heap) (q := (j.pl.vm + word off, k))
    (field_apart small off k 424 8 ⟨fits, by decide⟩ (by omega)))
    (h.holds.engine.read.field off k fits).1 (off := 0) (k := k) (by omega)
  rwa [show j.pl.vm + word off + word 0 = j.pl.vm + word off from BitVec.add_zero _] at this

/-- At the end of a script the loop is ready with any pointer. -/
theorem Ready.tapped (h : Ready j w m) (old : j.ctx.sigVersion ≠ .tapscript)
    (table : j.pl.table.toNat % 8 = 0) (done : w.pos = j.ctx.script.length) :
    Ready (j.tapped o) w (tapped j.pl.vm o m) := by
  have H := h.holds
  have e := H.engine
  have grown := h.tap_grown (o := o)
  have same : ∀ x, w.I x → w.I x ∧ Loop.tapped j.pl.vm o m x = m x :=
    fun x mem => ⟨mem, h.tap_inputs mem⟩
  have none (tap : Word) : tapWords tap j.ctx.sigVersion = [] := by
    revert old
    cases j.ctx.sigVersion <;> simp [tapWords]
  have cells_ : cells (j.tapped o).pl w.conds w.room j.ctx.sigVersion =
      cells j.pl w.conds w.room j.ctx.sigVersion := by
    unfold cells
    rw [none, none]
    rfl
  have keep {q : Word × Nat} (mem : q ∈ cells j.pl w.conds w.room j.ctx.sigVersion) :
      ∀ x, Hits q x → Loop.tapped j.pl.vm o m x = m x := tapped_kept (h.tap_apart mem)
  have fits {q : Word × Nat} (mem : q ∈ cells j.pl w.conds w.room j.ctx.sigVersion) :
      q.1.toNat + q.2 ≤ 2 ^ 64 := (H.owned q mem).read.1
  have field (off k : Nat) (fits : off + k ≤ 440) (away : off + k ≤ 424 ∨ 432 ≤ off) :=
    h.tap_field (o := o) (heap := m) fits away
  have frame := (GoSpent.store (rs := [(j.pl.vm + 424, 8)]) (heap := Loop.tapped j.pl.vm o m)
    h.tap_own (.head _) storeLE_changes).frame h.frame fun x mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact h.tap_own.apart x mem
  have empty : j.ctx.script.drop w.pos = [] := List.drop_eq_nil_of_le (by omega)
  exact {
    frame := frame.rebase
    area := h.area
    holds := {
      owned := fun r mem => (H.owned r (cells_ ▸ mem)).after grown
      apart := by
        change (cells (j.tapped o).pl w.conds w.room j.ctx.sigVersion).Pairwise Apart
        rw [cells_]
        exact H.apart
      still := fun r mem => (H.still r mem).after grown
      clear := fun r mem q two => H.clear r mem q (cells_ ▸ two)
      engine := e.next (pl' := (j.tapped o).pl) same ⟨rfl, rfl, rfl, rfl⟩ rfl
        ⟨(field 128 8 (by decide) (by decide)).trans e.scripts.1,
          (field 136 8 (by decide) (by decide)).trans e.scripts.2⟩
        ⟨(field 152 8 (by decide) (by decide)).trans e.index.1, e.index.2⟩
        (ScriptAt.kept ⟨table, e.record, e.size, e.code⟩ same) tapped_read
      stack := by
        obtain ⟨items, eq, st⟩ := H.stack
        exact ⟨items, eq, stacked_kept st same (field 296 8 (by decide) (by decide))
          (keep (List.mem_of_getElem? (i := 5) rfl)) (fits (List.mem_of_getElem? (i := 5) rfl))⟩
      altStack := by
        obtain ⟨items, eq, st⟩ := H.altStack
        exact ⟨items, eq, stacked_kept st same (field 328 8 (by decide) (by decide))
          (keep (List.mem_of_getElem? (i := 6) rfl)) (fits (List.mem_of_getElem? (i := 6) rfl))⟩
      record := ⟨(field 352 8 (by decide) (by decide)).trans H.record.1,
        (field 360 8 (by decide) (by decide)).trans H.record.2.1,
        (field 368 8 (by decide) (by decide)).trans H.record.2.2⟩
      conditions := ⟨H.conditions.1, H.conditions.2.1, H.conditions.2.2.1,
        conds_kept H.conditions.2.2.2 (keep (List.mem_of_getElem? (i := 7) rfl)) H.conditions.2.1
          (fits (List.mem_of_getElem? (i := 7) rfl))⟩
      count := ⟨(field 376 8 (by decide) (by decide)).trans H.count.1, H.count.2⟩
      separator := ⟨(field 168 8 (by decide) (by decide)).trans H.separator.1, H.separator.2⟩
      tap := by
        change TapHolds _ _ _ _ _ j.ctx.sigVersion
        revert old
        cases j.ctx.sigVersion <;> simp [TapHolds] }
    small := h.small
    token := ⟨⟨(field 176 8 (by decide) (by decide)).trans h.token.1.1,
      (field 184 8 (by decide) (by decide)).trans h.token.1.2.1,
      (field 192 8 (by decide) (by decide)).trans h.token.1.2.2.1,
      (field 204 4 (by decide) (by decide)).trans h.token.1.2.2.2.1,
      (field 248 8 (by decide) (by decide)).trans h.token.1.2.2.2.2⟩, h.token.2⟩
    position := ⟨(congrArg (fun x : Word => x.truncate 32 + 1)
      (field 208 4 (by decide) (by decide))).trans h.position.1, h.position.2⟩
    nested := h.nested
    parsed := h.parsed
    parses := h.parses
    reaches := h.reaches
    mode := fun t mem => by
      change t ∈ Token.readAll (j.ctx.script.drop w.pos) at mem
      rw [empty, Token.readAll] at mem
      cases mem
    extra := j.steady _ _ _ _ h.extra same
    enough := by
      have one : (j.ctx.script.length - w.pos) * j.fee + j.hoard w.st.validationWeight w.room +
        w.spare ≤ j.H.room m := h.enough
      have two := grown.room
      change (j.ctx.script.length - w.pos) * j.fee + j.hoard w.st.validationWeight w.room +
        w.spare ≤ j.H.room (Loop.tapped j.pl.vm o m)
      omega }

/-- The room for one more script stays. -/
theorem Spare.tapped (S : Spare j w cap m) (h : Ready j w m)
    (old : j.ctx.sigVersion ≠ .tapscript) : Spare (j.tapped o) w cap (tapped j.pl.vm o m) where
  header := (h.tap_field (off := 144) (k := 8) (by decide) (by decide)).trans S.header
  table := S.table
  records := S.records
  space := S.space
  extra r mem := by
    refine ⟨((S.extra r mem).1).after h.tap_grown, fun q one => (S.extra r mem).2 q
      (one.imp_right fun one => ?_)⟩
    unfold cells at one ⊢
    refine (List.mem_append.mp one).elim (List.mem_append_left _) fun one => ?_
    change q ∈ tapWords o j.ctx.sigVersion at one
    revert old one
    cases j.ctx.sigVersion <;> simp [tapWords]

end BtcLean.Impl.ISA.Loop
