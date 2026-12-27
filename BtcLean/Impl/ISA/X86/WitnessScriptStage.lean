import BtcLean.Impl.ISA.X86.WitnessScriptCopy
import BtcLean.Impl.ISA.X86.WitnessScriptLengths

/-!
  # ExecuteWitnessScript with its own script stack on x86-64

  After the copy the function owns a script stack in the format of
  EvalScript. The header of this stack lies in its frame.

  Checked claims:
  * The finished copy is such a stack with the items of the caller.
  * The stack survives stores to other slots and to the caller's ranges.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

/-- The local variables `vals` and the script stack `rows`. -/
structure ExecuteStage {p : Permissions} (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (C : ExecuteCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory)
    (vals : List (Word × Nat × Word)) (out : Word) (cap : Nat) (rows : List StackRow) : Prop where
  /-- The variables and the storage. -/
  state : FrameState H S base start executeShape C.sp C.rest mine k m vals
    (stackBlocks out cap rows)
  /-- The script stack. -/
  stack : StackVector m (C.sp + 64#64) out cap rows

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs new out : Word} {C : ExecuteCall}
  {mine rs os : List (Word × Nat)} {k cap i : Nat} {rows done : List StackRow}
  {vals news : List (Word × Nat × Word)}

/-- The header of the stack is a slot of the frame. -/
theorem headerSlot (fixed : ExecuteFixed p H lib S base fs C) : Part (C.sp + 64#64, 24) S :=
  fixed.stacked (os := [(64#64, 24)]) (by decide) _ (by simp [spots])

/-- The stack survives changes to other slots and to the caller's ranges. -/
theorem ExecuteStage.after (h : ExecuteStage H S base start C mine k m vals out cap rows)
    (fixed : ExecuteFixed p H lib S base fs C) (keep : H.Keeps (rs ++ spots C.sp os) m heap)
    (own : ∀ r ∈ rs, ∃ q ∈ C.rest, Part r q) (fit : executeShape.Fits os)
    (gap : ∀ o ∈ os, SlotsApart o (64#64, 24)) :
    StackVector heap (C.sp + 64#64) out cap rows := by
  refine h.stack.keeps keep (h.state.work.owned (r := (C.sp + 64#64, 24))
    ⟨S, List.mem_cons_self, headerSlot fixed⟩) (fun b mem => h.state.owned mem)
    (fun r mem => ?_) fun r mem b mem' => ?_
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, mem, part⟩ := own r mem
      exact ((fixed.apart q mem).mono (executeShape.slots (os := [(64#64, 24)]) (by decide) _
        (by simp [spots]))).symm.mono part
    · exact spots_apart (os := os) (zs := [(64#64, 24)]) (by simpa using gap) r mem _
        (List.mem_singleton_self _)
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, mem, part⟩ := own r mem
      exact h.state.away (part.trans (fixed.inside q mem)) b mem'
    · exact h.state.away (fixed.stacked fit r mem) b mem'

/-- Stores to other slots and to the caller's ranges keep the stage. -/
theorem ExecuteStage.changes (h : ExecuteStage H S base start C mine k m vals out cap rows)
    (fixed : ExecuteFixed p H lib S base fs C) (keep : Changes (rs ++ spots C.sp os) m heap)
    (own : ∀ r ∈ rs, ∃ q ∈ C.rest, Part r q) (fit : executeShape.Fits os)
    (gap : ∀ o ∈ os, SlotsApart o (64#64, 24)) (cells : Cells heap C.sp news) :
    ExecuteStage H S base start C mine k heap news out cap rows := by
  have own' : ∀ r ∈ rs, ∃ q ∈ C.rest ++ stackBlocks out cap rows, Part r q := fun r mem =>
    have ⟨q, mem, part⟩ := own r mem
    ⟨q, List.mem_append_left _ mem, part⟩
  exact ⟨h.state.changes fixed keep own' fit cells,
    h.after fixed (h.state.own fixed keep own' fit) own fit gap⟩

/-- Every element can be read. -/
theorem ExecuteStage.now (h : ExecuteStage H S base start C mine k m vals out cap rows)
    (fixed : ExecuteFixed p H lib S base fs C) (lt : i < rows.length) :
    RowNow p.readable m (out + word (24 * i)) rows[i] := by
  have row := h.stack.rows i lt
  have := row.fits
  have := row.small
  obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le lt h.stack.fits)
  refine ⟨fixed.ses.readable h.state.work (r := (_, 24)) ⟨b, List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_left _ mem)), part⟩ (by simp), row.first, row.last,
    by omega, ?_, row.data⟩
  by_cases none : rows[i].bytes = []
  · rw [none]
    exact ⟨by have := rows[i].ptr.isLt; simp only [List.length_nil]; omega,
      fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  · obtain ⟨b, mem, part⟩ := row.inside none
    exact fixed.ses.readable h.state.work (r := (rows[i].ptr, rows[i].bytes.length))
      ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (row_block (List.getElem_mem lt) mem)),
        part⟩ (by dsimp only; omega)

/-- The variables during the length test. -/
def ExecuteCall.testing (C : ExecuteCall) (stop : Word) : List (Word × Nat × Word) :=
  (40#64, 8, stop) :: C.cells

/-- The finished copy is a script stack once its end is stored. -/
theorem ExecuteStage.of_copy {dst : Word} (fixed : ExecuteFixed p H lib S base fs C)
    (few : rows.length ≤ 8000512) (some : new ≠ 0) (none : rows ≠ [])
    (count : done.length = rows.length)
    (h : ExecuteCopy H S base start C mine k m new dst rows done []) :
    ExecuteStage H S base start C mine k
      (storeLE 8 m (C.sp + 72#64) (new + word (24 * rows.length))) (C.testing dst) new rows.length
      done := by
  have keep : Changes (spots C.sp [(72#64, 8)]) m
      (storeLE 8 m (C.sp + 72#64) (new + word (24 * rows.length))) := by
    simpa [spots] using storeLE_changes
  have cells : Cells (storeLE 8 m (C.sp + 72#64) (new + word (24 * rows.length))) C.sp
      (C.copying new dst rows.length) := by
    refine h.state.cells.changes keep (spots_apart ?_)
    simp only [ExecuteCall.copying, ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have h1 := h.frame fixed few keep (by decide) cells
  have pos := List.length_pos_iff.mpr none
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega,
    ⟨fun eq => absurd eq (by omega), fun eq => absurd eq some⟩, h1.copied⟩
  · have := h1.state.forget (news := C.testing dst) (List.forall_mem_cons.mpr
      ⟨List.mem_cons_self, fun v mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))⟩)
    simpa only [copyBlocks, stackBlocks, List.append_nil, blocks_some (show 24 * rows.length ≠ 0
      by omega), List.singleton_append] using this
  · exact cells (64#64, 8, new) (by simp [ExecuteCall.copying])
  · rw [BitVec.add_assoc, count]
    exact StackReads.eight ..
  · rw [BitVec.add_assoc]
    exact cells (80#64, 8, _) (by simp [ExecuteCall.copying])

/-- The copy has the items of the caller. -/
theorem copy_items {dst : Word} (count : done.length = rows.length)
    (h : ExecuteCopy H S base start C mine k m new dst rows done []) :
    stackItems done = stackItems rows := by
  have same := h.same
  rw [count, List.take_length] at same
  rw [stackItems, stackItems, same]

end BtcLean.Impl.ISA.X86.Witness
