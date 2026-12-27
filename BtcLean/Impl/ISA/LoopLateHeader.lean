import BtcLean.Impl.ISA.LoopLate

/-!
  # The words of btcd's loop after a change of the header of the main stack

  verifyWitnessProgram can move the table of the main stack. Then it also changes the header of
  this stack. This module does not depend on the architecture.

  Checked claims:
  * The changes keep the index of the script, the depth of the altstack and the number of
    counted opcodes.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

variable {j : Job} {w : Turn} {m heap out : Memory} {cost more : Nat} {rs ex : List (Word × Nat)}
  {q : Word × Nat}

/-- A part of the engine that is apart from the changes keeps its bytes. The first changes are
those since the last known state of the loop. -/
theorem Primed.header_kept (h : Primed j w m) (E : Extra j w ex m)
    (first : GoSpent j.H w.a.sp rs cost m heap)
    (s : GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: lateWords j.pl) more heap out)
    (mem : q ∈ stillWords j.pl.vm ∨ ∃ i, i ≠ 5 ∧ i < 7 ∧
      (cells j.pl w.conds w.room j.ctx.sigVersion)[i]? = some q)
    {off n : Nat} (inside : Part (j.pl.vm + BitVec.ofNat 64 off, n) q)
    (fits : off + n ≤ 440) (away : (off + n ≤ 128 ∨ 152 ≤ off) ∧ (off + n ≤ 288 ∨ 312 ≤ off)) :
    ∀ x, Hits (j.pl.vm + BitVec.ofNat 64 off, n) x → out x = heap x := by
  intro x hit
  have big := inside x hit
  have small := h.holds.engine.read.1
  have cell : q ∈ stillWords j.pl.vm ∨ q ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    mem.imp_right fun ⟨_, _, _, mem⟩ => List.mem_of_getElem? mem
  have safe : j.H.Safe w.a.sp m x := by
    obtain ⟨o, lt, rfl⟩ := big.offset
    exact cell.elim (fun mem => (h.holds.still q mem).safe.2 o lt)
      fun mem => (h.holds.owned q mem).safe.2 o lt
  refine s.kept x (safe.grown first.grown) fun r one => ?_
  by_contra! hits
  rcases List.mem_append.mp one with one | one
  · exact (E r one).2 q cell x hits big
  simp only [lateWords, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl | rfl
  · exact field_apart small off n 288 24 ⟨fits, by decide⟩ (by omega) x hit hits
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

/-- The changes keep the index of the script and the two cleared words. -/
theorem Primed.header_words (h : Primed j w m) (E : Extra j w ex m)
    (first : GoSpent j.H w.a.sp rs cost m heap)
    (s : GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: lateWords j.pl) more heap out) :
    readLE out (j.pl.vm + 152) 8 = readLE heap (j.pl.vm + 152) 8 ∧
      readLE out (j.pl.vm + 328) 8 = readLE heap (j.pl.vm + 328) 8 ∧
      readLE out (j.pl.vm + 376) 8 = readLE heap (j.pl.vm + 376) 8 := by
  have field (off : Nat) (fits : off + 8 ≤ 440) :=
    (h.holds.engine.read.field off 8 fits).1
  exact ⟨read_first (h.header_kept E first s (q := (j.pl.vm + 128, 40)) (.inl (.head _))
      (off := 152) (n := 8) (.offsets (by simp)) (by decide) (by decide)) (field 152 (by decide))
      le_rfl,
    read_first
      (h.header_kept E first s (q := (j.pl.vm + 328, 8)) (.inr ⟨2, by decide, by decide, rfl⟩)
      (off := 328) (n := 8) .refl (by decide) (by decide)) (field 328 (by decide)) le_rfl,
    read_first
      (h.header_kept E first s (q := (j.pl.vm + 376, 8)) (.inr ⟨4, by decide, by decide, rfl⟩)
      (off := 376) (n := 8) .refl (by decide) (by decide)) (field 376 (by decide)) le_rfl⟩

/-- The changes of the call are changes between two scripts and a change of the header. -/
theorem header_spread {pl : Place} {H : GoHeap} {sp : Word}
    (first : GoSpent H sp (turnWords pl) cost m heap)
    (s : GoSpent H sp (ex ++ (pl.vm + 288, 24) :: lateWords pl) more heap out) :
    GoSpent H sp (ex ++ (pl.vm + 288, 24) :: turnWords pl) (cost + more) m out :=
  (first.wider (fun _ mem => List.mem_append_right _ (.tail _ mem)) le_rfl).trans
    (s.mono fun r mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨r, List.mem_append_left _ mem, 0, (BitVec.add_zero _).symm, by omega⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_append_right _ (.head _), 0, (BitVec.add_zero _).symm, by omega⟩
      · obtain ⟨q, one, rest⟩ := late_part r mem
        exact ⟨q, List.mem_append_right _ (.tail _ one), rest⟩)

end BtcLean.Impl.ISA.Loop
