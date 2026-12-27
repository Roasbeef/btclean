import BtcLean.Impl.ISA.LoopSaved
import BtcLean.Impl.ISA.LoopSpread

/-!
  # The changes after the second script of a P2SH input

  After the output script of a P2SH input btcd changes only the main stack and
  the header of its list of scripts, until it goes on. This module does not
  depend on the architecture.

  Checked claims:
  * These changes keep the index, the cleared words and the saved stack, also if
    ranges change that are apart from the words of the loop.
  * Other changes that spare the slice of the saved stack also keep it.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words that change after the check of the output script: the header of the
list of scripts, the depth of the main stack and its rows. -/
def lateWords (pl : Place) : List (Word × Nat) :=
  [(pl.vm + 128, 24), (pl.vm + 296, 8), (pl.main, 24 * pl.rows)]

variable {j : Job} {w : Turn} {m heap out : Memory} {cost more : Nat} {rs ex : List (Word × Nat)}
  {q : Word × Nat} {b : Word} {items : List Item}

/-- They are parts of the words that may change between two scripts. -/
theorem late_part {pl : Place} : ∀ r ∈ lateWords pl, ∃ q ∈ turnWords pl, ∃ o,
    r.1 = q.1 + word o ∧ o + r.2 ≤ q.2 := fun r mem => by
  have zero (x : Word) : x = x + word 0 := (BitVec.add_zero x).symm
  simp only [lateWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨(pl.vm + 128, 40), .head _, 0, zero _, show 0 + 24 ≤ 40 by decide⟩
  · exact ⟨(pl.vm + 296, 8), by simp [turnWords], 0, zero _, show 0 + 8 ≤ 8 by decide⟩
  · exact ⟨(pl.main, 24 * pl.rows), by simp [turnWords], 0, zero _, by simp⟩

/-- These are changes between two scripts. -/
theorem late_turn {pl : Place} {H : GoHeap} {sp : Word}
    (s : GoSpent H sp (lateWords pl) cost m heap) : GoSpent H sp (turnWords pl) cost m heap :=
  s.mono late_part

/-- The same with other ranges. -/
theorem late_spread {pl : Place} {H : GoHeap} {sp : Word}
    (s : GoSpent H sp (turnWords pl ++ (ex ++ lateWords pl)) cost m heap) :
    GoSpent H sp (ex ++ turnWords pl) cost m heap :=
  s.mono fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨r, List.mem_append_right _ mem, 0, (BitVec.add_zero _).symm, by omega⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨r, List.mem_append_left _ mem, 0, (BitVec.add_zero _).symm, by omega⟩
    · obtain ⟨q, one, rest⟩ := late_part r mem
      exact ⟨q, List.mem_append_right _ one, rest⟩

/-- A part of the engine that is apart from the changes keeps its bytes. The
first changes are those since the last known state of the loop. -/
theorem Primed.late_kept (h : Primed j w m) (E : Extra j w ex m)
    (first : GoSpent j.H w.a.sp rs cost m heap)
    (s : GoSpent j.H w.a.sp (ex ++ lateWords j.pl) more heap out)
    (mem : q ∈ stillWords j.pl.vm ∨ ∃ i, i ≠ 5 ∧ i < 7 ∧
      (cells j.pl w.conds w.room j.ctx.sigVersion)[i]? = some q)
    {off n : Nat} (inside : Part (j.pl.vm + BitVec.ofNat 64 off, n) q)
    (fits : off + n ≤ 440) (away : (off + n ≤ 128 ∨ 152 ≤ off) ∧ (off + n ≤ 296 ∨ 304 ≤ off)) :
    ∀ x, Hits (j.pl.vm + BitVec.ofNat 64 off, n) x → out x = heap x := by
  intro x hit
  have big := inside x hit
  have small := h.holds.engine.read.1
  have safe : j.H.Safe w.a.sp m x := by
    obtain ⟨o, lt, rfl⟩ := big.offset
    rcases mem with mem | ⟨i, _, _, mem⟩
    · exact (h.holds.still q mem).safe.2 o lt
    · exact (h.holds.owned q (List.mem_of_getElem? mem)).safe.2 o lt
  refine s.kept x (safe.grown first.grown) fun r one => ?_
  by_contra! hits
  rcases List.mem_append.mp one with one | one
  · exact (E r one).2 q (mem.imp_right fun ⟨_, _, _, mem⟩ => List.mem_of_getElem? mem) x hits big
  simp only [lateWords, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact field_apart small off n 128 24 ⟨fits, by decide⟩ (by omega) x hit hits
  · exact field_apart small off n 296 8 ⟨fits, by decide⟩ (by omega) x hit hits
  · rcases mem with mem | ⟨i, ne, lt, mem⟩
    · exact h.holds.clear q mem _ (by simp [cells]) x big hits
    · obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp mem
      have at_ : 5 < (cells j.pl w.conds w.room j.ctx.sigVersion).length := by
        simp [cells, openWords]
      have := h.holds.cell_apart bound at_ ne
      rw [eq] at this
      exact this x big hits

/-- They keep the fields for the witness program. -/
theorem Primed.late_fields (h : Primed j w m) (E : Extra j w ex m)
    (first : GoSpent j.H w.a.sp rs cost m heap)
    (s : GoSpent j.H w.a.sp (ex ++ lateWords j.pl) more heap out) :
    ∀ x, Hits (j.pl.vm + 384, 48) x → out x = heap x := by
  have small := h.holds.engine.read.1
  have span := h.holds.fields h.frame.safe fun r mem => (h.holds.still r mem).safe
  intro x hit
  obtain ⟨o, lt, rfl⟩ := hit.offset
  refine s.kept _ ((span.2 o lt).grown first.grown) fun r one => ?_
  by_contra! hits
  rcases List.mem_append.mp one with one | one
  · exact h.fields_apart (E r one).1 (fun q still => ((E r one).2 q (.inl still)).symm) _ hit hits
  simp only [lateWords, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact field_apart small 384 48 128 24 (by decide) (by decide) _ hit hits
  · exact field_apart small 384 48 296 8 (by decide) (by decide) _ hit hits
  · exact h.fields_apart (h.holds.owned _ (by simp [cells]))
      (fun q mem => h.holds.clear q mem _ (by simp [cells])) _ hit hits

/-- The changes keep the index of the script and the two cleared words. -/
theorem Primed.late_words (h : Primed j w m) (E : Extra j w ex m)
    (first : GoSpent j.H w.a.sp rs cost m heap)
    (s : GoSpent j.H w.a.sp (ex ++ lateWords j.pl) more heap out) :
    readLE out (j.pl.vm + 152) 8 = readLE heap (j.pl.vm + 152) 8 ∧
      readLE out (j.pl.vm + 328) 8 = readLE heap (j.pl.vm + 328) 8 ∧
      readLE out (j.pl.vm + 376) 8 = readLE heap (j.pl.vm + 376) 8 := by
  have field (off : Nat) (fits : off + 8 ≤ 440) :=
    (h.holds.engine.read.field off 8 fits).1
  exact ⟨read_first (h.late_kept E first s (q := (j.pl.vm + 128, 40)) (.inl (.head _)) (off := 152)
      (n := 8) (.offsets (by simp)) (by decide) (by decide)) (field 152 (by decide)) le_rfl,
    read_first
      (h.late_kept E first s (q := (j.pl.vm + 328, 8)) (.inr ⟨2, by decide, by decide, rfl⟩)
      (off := 328) (n := 8) .refl (by decide) (by decide)) (field 328 (by decide)) le_rfl,
    read_first
      (h.late_kept E first s (q := (j.pl.vm + 376, 8)) (.inr ⟨4, by decide, by decide, rfl⟩)
      (off := 376) (n := 8) .refl (by decide) (by decide)) (field 376 (by decide)) le_rfl⟩

/-- They also keep the saved stack. -/
theorem Primed.late (h : Primed j w m) (first : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap)
    (s : GoSpent j.H w.a.sp (lateWords j.pl) more heap out)
    (saved : Saved j.p w.I heap j.pl.vm b items) : Saved j.p w.I out j.pl.vm b items := by
  have same : ∀ x, w.I x → out x = heap x := fun x mem =>
    ((h.stretch (turn_spent (first.trans (late_turn s)))).1 x mem).trans
      ((h.stretch (turn_spent first)).1 x mem).symm
  exact saved.kept (fun x mem => ⟨mem, same x mem⟩)
    (h.late_kept .none first s (q := (j.pl.vm + 176, 112)) (.inl (.tail _ (.head _))) (off := 264)
      (n := 24) (.offsets (by simp)) (by decide) (by decide)) h.holds.engine.read.1

/-- Changes that are apart from the slice of the saved stack keep it. -/
theorem Primed.copy_kept (h : Primed j w m) (spent : GoSpent j.H w.a.sp rs cost m heap)
    (away : ∀ r ∈ rs, Apart (j.pl.vm + 264, 24) r) :
    ∀ x, Hits (j.pl.vm + 264, 24) x → heap x = m x := by
  intro x hit
  have inside : Part (j.pl.vm + 264, 24) (j.pl.vm + 176, 112) := .offsets (by simp)
  obtain ⟨o, lt, rfl⟩ := (inside x hit).offset
  refine spent.kept _ ((h.holds.still _ (.tail _ (.head _))).safe.2 o lt) fun r one => ?_
  by_contra! hits
  exact away r one _ hit hits

end BtcLean.Impl.ISA.Loop
