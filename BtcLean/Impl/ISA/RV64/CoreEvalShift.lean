import BtcLean.Impl.ISA.RV64.CoreEvalLoaded
import BtcLean.Impl.ISA.RV64.CoreEvalRetop

/-!
  # Moving headers while vectors are in the frame on RV64

  OP_2ROT, OP_TUCK, OP_PICK and OP_ROLL move single headers inside the outer
  block while the frame holds copied elements.

  Checked claims:
  * `Loaded.rehead`: the vectors survive any new order of the headers.
  * `Loaded.shift`: one header moves to a lower place and its old place is
    cleared. The block of the element that was at the lower place has no
    owner then.
  * `Loaded.cut`: cleared headers at the end leave the stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out : Word} {E : EvalCall}
  {mine more more' os : List (Word × Nat)} {k n room cap i j : Nat} {last : List UInt8}
  {rows rest front : List StackRow} {vs : List Spare} {row : StackRow}

/-- A new row at one place exchanges the blocks of two elements. -/
theorem rowBlocks_set (lt : i < rows.length) :
    (rowBlocks (rows.set i row) ++ rows[i].blocks).Perm (rowBlocks rows ++ row.blocks) := by
  have split : rows = rows.take i ++ rows[i] :: rows.drop (i + 1) := by simp
  have set : rows.set i row = rows.take i ++ row :: rows.drop (i + 1) :=
    List.set_eq_take_append_cons_drop.trans (ite_eq_left lt)
  conv_rhs => rw [split]
  rw [set]
  simp only [rowBlocks, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine (List.perm_append_comm_assoc _ _ _).trans ?_
  refine List.Perm.trans ?_ (List.perm_append_comm_assoc _ _ _)
  exact List.Perm.append_left _ List.perm_append_comm

/-- A move among the top elements leaves the ones below them alone. -/
theorem move_append {q : Nat} (lt : i + q < rest.length) :
    ((front ++ rest).set (front.length + i) ((front ++ rest)[front.length + i + q]'(by
      rw [List.length_append]; omega))).set (front.length + i + q) row =
      front ++ (rest.set i rest[i + q]).set (i + q) row := by
  have at_ : (front ++ rest)[front.length + i + q]'(by rw [List.length_append]; omega) =
      rest[i + q] := by
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  rw [at_, List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
  congr 3 <;> omega

/-- The headers of the elements have been written in a new order while the
frame holds vectors. -/
theorem Loaded.rehead (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more) (some : cap ≠ 0)
    (keep : Changes (moveRanges E out cap os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (gap2 : ∀ o ∈ os, ∀ v ∈ vs, SlotsApart o v.header)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520)
    (headers : ∀ i (lt : i < rest.length), HeaderOf heap (out + word (24 * i)) rest[i])
    (holds : ∀ row ∈ rest, RowHeld m row)
    (end_ : readLE heap (E.vec + 8#64) 8 = out + word (24 * rest.length))
    (fits : rest.length ≤ cap) (short : ∀ row ∈ rest, row.bytes.length ≤ 520)
    (same : (rowBlocks rest ++ more').Perm (rowBlocks rows ++ more)) :
    Loaded H S base start E mine k heap n old room last out cap rest vs more' := by
  have stage := h.stage.restack fixed some keep gap fit headers holds end_ fits short
    (more := more' ++ vs.flatMap Spare.blocks) (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact same.append_right _)
  have mem : (out, 24 * cap) ∈ stageBlocks old room out cap rows
      (more ++ vs.flatMap Spare.blocks) := by
    simp [stageBlocks, stackBlocks, blocks_some (ptr := out) (cap := 24 * cap) (by omega)]
  have outerS : Apart (out, 24 * cap) S := h.stage.work.away _ (List.mem_append_left _ mem)
  have others : ∀ b ∈ vs.flatMap Spare.blocks, Apart (out, 24 * cap) b := by
    have order : (stageBlocks old room out cap rows (more ++ vs.flatMap Spare.blocks) ++
        mine).Perm ((out, 24 * cap) :: (scriptBlocks old room ++ (rowBlocks rows ++
          (more ++ vs.flatMap Spare.blocks)) ++ mine)) := by
      have := List.perm_middle (a := (out, 24 * cap)) (l₁ := scriptBlocks old room)
        (l₂ := rowBlocks rows ++ ((more ++ vs.flatMap Spare.blocks) ++ mine))
      simpa only [stageBlocks, stackBlocks, blocks_some (ptr := out) (cap := 24 * cap)
        (show 24 * cap ≠ 0 by omega), List.append_assoc, List.cons_append,
        List.nil_append] using this
    exact fun b own => (List.pairwise_cons.mp (h.stage.work.perm order).apart).1 b
      (by simp only [List.mem_append]; tauto)
  refine h.keeps fixed stage (.changes keep fun r own => h.stage.work.owned ?_)
    (List.forall_mem_cons.mpr ⟨fun v own => ?_, List.forall_mem_cons.mpr
      ⟨fun v own => ?_, fun r mem' v own => ?_⟩⟩)
    (List.forall_mem_cons.mpr ⟨others, List.forall_mem_cons.mpr
      ⟨h.away ((vecEnd E).trans fixed.inside), fun r mem' =>
        h.away ((E.slots fit r mem').trans fixed.frame.inside)⟩⟩)
  · rcases List.mem_cons.mp own with rfl | own
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), .refl⟩
    · rcases List.mem_cons.mp own with rfl | own
      · exact ⟨S, List.mem_cons_self, (vecEnd E).trans fixed.inside⟩
      · exact ⟨S, List.mem_cons_self, (E.slots fit r own).trans fixed.frame.inside⟩
  · exact outerS.mono_right (fixed.frame.slot _ 24 (Spare.fit (h.slots v own)))
  · exact ((fixed.apart.mono (E.slots spare_fit _ (List.mem_map_of_mem
      (h.slots v own)))).mono_right (vecEnd E)).symm
  · obtain ⟨o, own', rfl⟩ := List.mem_map.mp mem'
    exact (gap2 o own' v own).spots

/-- One header moves to a lower place, and its old place is cleared. -/
theorem Loaded.shift (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (lt : i < j) (le : j < rows.length)
    (keep : Changes ((out + word (24 * i), 24) :: (out + word (24 * j), 24) :: spots E.sp os)
      m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (gap2 : ∀ o ∈ os, ∀ z ∈ spareSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520)
    (new : HeaderOf heap (out + word (24 * i)) rows[j])
    (clear : HeaderOf heap (out + word (24 * j)) noRow) :
    Loaded H S base start E mine k heap n old room last out cap
      ((rows.set i rows[j]).set j noRow) vs (rows[i].blocks ++ more) := by
  have fits := h.stage.stack.fits
  have small := h.stage.stack.small
  have inner (a : Nat) (lt : a < rows.length) :
      Part (out + word (24 * a), 24) (out, 24 * cap) := by
    refine Part.at_ (s := (out, 24 * cap)) (word (24 * a)) 24 ?_
    rw [X86.Counts.value (by omega)]
    dsimp only
    omega
  have side (a b : Nat) (ne : a ≠ b) (la : a < rows.length) (lb : b < rows.length) :
      Apart (out + word (24 * a), 24) (out + word (24 * b), 24) := by
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · simpa using headers_apart (out := out) (a := 1) (b := 1) small lt (by omega)
    · simpa using (headers_apart (out := out) (a := 1) (b := 1) small lt (by omega)).symm
  have away (a : Nat) (lt : a < rows.length) :
      Apart (E.vec, 24) (out + word (24 * a), 24) ∧ Apart E.range (out + word (24 * a), 24) := by
    simpa using h.stage.headerAway fixed (i := a) (j := 1) one_pos (by omega)
  have stay : ∀ row ∈ (rows.set i rows[j]).set j noRow, row = noRow ∨ row ∈ rows := by
    intro row mem
    rcases List.mem_or_eq_of_mem_set mem with mem | eq
    · rcases List.mem_or_eq_of_mem_set mem with mem | eq
      · exact .inr mem
      · exact .inr (eq ▸ List.getElem_mem le)
    · exact .inl eq
  have clearVec : Clear ((out + word (24 * i), 24) :: (out + word (24 * j), 24) :: spots E.sp os)
      (E.vec + 8#64) 8 :=
    .apart (r := (E.vec + 8#64, 8)) (List.forall_mem_cons.mpr
      ⟨((away i (by omega)).1.mono (vecEnd E)).symm, List.forall_mem_cons.mpr
        ⟨((away j le).1.mono (vecEnd E)).symm, fun r mem =>
          (fixed.apart.mono (E.slots fit r mem)).mono_right (vecEnd E)⟩⟩)
  refine h.rehead fixed (by omega) (keep.parts (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_self, inner i (by omega)⟩, List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_cons_self, inner j le⟩, fun r mem =>
        ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem), .refl⟩⟩⟩)) gap
    (fun o own v mem => gap2 o own _ (h.slots v mem)) fit
    (fun a la => ?_) (fun row mem => ?_) ?_ (by simpa using fits) (fun row mem => ?_) ?_
  · simp only [List.length_set] at la
    by_cases atJ : j = a
    · subst atJ
      simpa using clear
    · by_cases atI : i = a
      · subst atI
        simpa [List.getElem_set_ne atJ] using new
      · rw [List.getElem_set_ne atJ, List.getElem_set_ne atI]
        exact (h.stage.headers la).changes keep (List.forall_mem_cons.mpr
          ⟨side i a atI (by omega) la, List.forall_mem_cons.mpr ⟨side j a atJ le la,
            fun r mem => (away a la).2.mono (E.slots fit r mem)⟩⟩)
  · rcases stay row mem with rfl | mem
    · exact holds_none
    · exact h.stage.holds row mem
  · rw [keep.read clearVec, h.stage.stack.last]
    simp
  · rcases stay row mem with rfl | mem
    · simp
    · exact h.stage.short row mem
  · have first := rowBlocks_set (rows := rows) (row := rows[j]) (i := i) (by omega)
    have second := rowBlocks_set (rows := rows.set i rows[j]) (row := noRow) (i := j)
      (by simpa using le)
    rw [List.getElem_set_ne (by omega)] at second
    have none : noRow.blocks = [] := by simp [StackRow.blocks, scriptBlocks]
    rw [none, List.append_nil] at second
    rw [← List.append_assoc]
    refine List.Perm.append_right _ ?_
    have both := (second.append_right rows[i].blocks).trans first
    rw [List.append_assoc] at both
    have both := ((List.perm_append_comm (l₁ := rows[j].blocks)).append_left _).symm.trans both
    rw [← List.append_assoc] at both
    exact (List.perm_append_right_iff _).mp both

/-- Cleared headers at the end leave the stack. -/
theorem Loaded.cut (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap
      (front ++ List.replicate j noRow) vs more) (pos : j ≠ 0)
    (keep : Changes ((E.vec + 8#64, 8) :: spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (gap2 : ∀ o ∈ os, ∀ z ∈ spareSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520)
    (end_ : readLE heap (E.vec + 8#64) 8 = out + word (24 * front.length)) :
    Loaded H S base start E mine k heap n old room last out cap front vs more := by
  have fits := h.stage.stack.fits
  rw [List.length_append, List.length_replicate] at fits
  have none : rowBlocks (List.replicate j noRow) = [] := by
    simp [rowBlocks, StackRow.blocks, scriptBlocks]
  refine h.rehead fixed (by omega) (keep.mono fun r mem => List.mem_cons_of_mem _ mem) gap
    (fun o own v mem => gap2 o own _ (h.slots v mem)) fit
    (fun i lt => ?_) (fun row mem => h.stage.holds row (List.mem_append_left _ mem)) end_
    (by omega) (fun row mem => h.stage.short row (List.mem_append_left _ mem)) ?_
  · have header := h.stage.headers (i := i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_left lt] at header
    obtain ⟨awayVec, awayFrame⟩ := h.stage.headerAway fixed (i := i) (j := 1) one_pos (by omega)
    rw [Nat.mul_one] at awayVec awayFrame
    exact header.changes keep (List.forall_mem_cons.mpr ⟨awayVec.mono (vecEnd E),
      fun r mem => awayFrame.mono (E.slots fit r mem)⟩)
  · simp only [rowBlocks, List.flatMap_append] at none ⊢
    rw [none, List.append_nil]

end BtcLean.Impl.ISA.RV64.CoreEval
