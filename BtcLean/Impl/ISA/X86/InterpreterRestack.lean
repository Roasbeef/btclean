import BtcLean.Impl.ISA.X86.InterpreterTemp

/-!
  # Rearranging the headers of the script stack on x86-64

  Several handlers move headers inside the outer block, clear headers that
  they have moved, or move the end of the stack. The blocks of the elements
  stay where they are, so only their owners change.

  Checked claims:
  * `Stage.restack`: the state holds the new elements if their headers are
    written and the blocks are the same up to their order.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- The three pointers of an element at `a`. -/
def HeaderOf (m : Memory) (a : Word) (row : StackRow) : Prop :=
  readLE m a 8 = row.ptr ∧ readLE m (a + 8#64) 8 = row.ptr + word row.bytes.length ∧
    readLE m (a + 16#64) 8 = row.ptr + word row.cap

/-- The block of an element holds its contents, wherever its header is. -/
structure RowHeld (m : Memory) (row : StackRow) : Prop where
  /-- The contents fit in the block. -/
  fits : row.bytes.length ≤ row.cap
  /-- The block is not larger than one request. -/
  small : row.cap ≤ 4000000
  /-- Only an element without a block has a null pointer. -/
  null : row.cap = 0 ↔ row.ptr = 0
  /-- The contents. -/
  data : ShaReply.argument m row.ptr (word row.bytes.length) = row.bytes

/-- An element without contents and without a block. -/
abbrev noRow : StackRow := ⟨0, 0, []⟩

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out a : Word} {E : EvalCall}
  {mine temp more os rs : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows rest : List StackRow} {row : StackRow}

/-- The header and the contents make up the element. -/
theorem at_iff : row.At m a ↔ HeaderOf m a row ∧ RowHeld m row :=
  ⟨fun h => ⟨⟨h.first, h.last, h.stop⟩, h.fits, h.small, h.null, h.data⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.fits, h.2.small, h.2.null, h.2.data⟩⟩

/-- An empty element without a block holds its contents. -/
theorem holds_none : RowHeld m noRow :=
  ⟨le_rfl, by decide, by simp, by simp [ShaReply.argument, word]⟩

/-- The contents survive changes that miss the block. -/
theorem RowHeld.changes (h : RowHeld m row) (keep : Changes rs m heap)
    (gap : ∀ r ∈ rs, ∀ b ∈ row.blocks, Apart r b) : RowHeld heap row := by
  refine ⟨h.fits, h.small, h.null, Eq.trans ?_ h.data⟩
  have fits := h.fits
  have small := h.small
  by_cases none : row.bytes.length = 0
  · simp [none, ShaReply.argument, word]
  refine keep.argument ?_
  rw [Counts.value (by omega)]
  exact Clear.apart (r := (row.ptr, row.bytes.length)) fun r mem =>
    (gap r mem (row.ptr, row.cap) (by simp [StackRow.blocks, blocks_some (ptr := row.ptr)
      (cap := row.cap) (by omega)])).mono_right (.head fits)

/-- Every element of the stack holds its contents. -/
theorem Stage.holds (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    ∀ row ∈ rows, RowHeld m row := by
  intro row mem
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  exact (at_iff.mp (h.stack.rows i lt)).2

/-- The ranges that change while headers move. -/
def moveRanges (E : EvalCall) (out : Word) (cap : Nat) (os : List (Word × Nat)) :
    List (Word × Nat) :=
  (out, 24 * cap) :: (E.vec + 8#64, 8) :: spots E.sp os

/-- The headers of the elements have been written in a new order. The
blocks of the elements that have left the stack are temporary now. -/
theorem Stage.restack (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) (some : cap ≠ 0)
    (keep : Changes (moveRanges E out cap os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (headers : ∀ i (lt : i < rest.length), HeaderOf heap (out + word (24 * i)) rest[i])
    (holds : ∀ row ∈ rest, RowHeld m row)
    (end_ : readLE heap (E.vec + 8#64) 8 = out + word (24 * rest.length))
    (fits : rest.length ≤ cap) (short : ∀ row ∈ rest, row.bytes.length ≤ 520)
    (same : (rowBlocks rest ++ more).Perm (rowBlocks rows ++ temp)) :
    Stage H S base start E mine k heap n old room last out cap rest more := by
  have outer : scriptBlocks out (24 * cap) = [(out, 24 * cap)] := blocks_some (by omega)
  have order : (stageBlocks old room out cap rest more).Perm
      (stageBlocks old room out cap rows temp) := by
    simp only [stageBlocks, stackBlocks, List.append_assoc]
    exact (same.append_left _).append_left _
  have mem : (out, 24 * cap) ∈ stageBlocks old room out cap rows temp := by
    simp [stageBlocks, stackBlocks, outer]
  have vecAway := h.away ((vecEnd E).trans fixed.inside)
  have away (r : Word × Nat) (own : r ∈ spots E.sp os) :=
    h.away ((E.slots fit r own).trans fixed.frame.inside)
  have outerS : Apart (out, 24 * cap) S := h.work.away _ (List.mem_append_left _ mem)
  have others : ∀ b ∈ scriptBlocks old room ++ (rowBlocks rows ++ temp),
      Apart (out, 24 * cap) b := by
    have order' : (stageBlocks old room out cap rows temp ++ mine).Perm
        ((out, 24 * cap) :: (scriptBlocks old room ++ (rowBlocks rows ++ temp) ++ mine)) := by
      have := List.perm_middle (a := (out, 24 * cap)) (l₁ := scriptBlocks old room)
        (l₂ := rowBlocks rows ++ (temp ++ mine))
      simpa only [stageBlocks, stackBlocks, outer, List.append_assoc, List.cons_append,
        List.nil_append] using this
    exact fun b own => (List.pairwise_cons.mp (h.work.perm order').apart).1 b
      (List.mem_append_left _ own)
  have inside : ∀ r ∈ moveRanges E out cap os,
      ∃ q ∈ S :: (stageBlocks old room out cap rows temp ++ mine), Part r q :=
    List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), .refl⟩,
        List.forall_mem_cons.mpr ⟨⟨S, List.mem_cons_self, (vecEnd E).trans fixed.inside⟩,
          fun r own => ⟨S, List.mem_cons_self, (E.slots fit r own).trans fixed.frame.inside⟩⟩⟩
  have keeps : H.Keeps (moveRanges E out cap os) m heap :=
    .changes keep fun r mem => h.work.owned (inside r mem)
  have slots : ∀ r ∈ moveRanges E out cap os, ∀ z ∈ spots E.sp stageSlots, Apart r z :=
    List.forall_mem_cons.mpr
      ⟨fun z own => outerS.mono_right ((E.slots stageSlots_fit z own).trans fixed.frame.inside),
        List.forall_mem_cons.mpr ⟨fun z own =>
          ((fixed.apart.mono (E.slots stageSlots_fit z own)).mono_right (vecEnd E)).symm,
          spots_apart gap⟩⟩
  have blocks : ∀ r ∈ moveRanges E out cap os,
      ∀ b ∈ scriptBlocks old room ++ (rowBlocks rows ++ temp), Apart r b := by
    have named (b : Word × Nat) (own : b ∈ scriptBlocks old room ++ (rowBlocks rows ++ temp)) :
        b ∈ stageBlocks old room out cap rows temp := by
      simp only [stageBlocks, stackBlocks, List.mem_append] at own ⊢
      tauto
    exact List.forall_mem_cons.mpr ⟨others, List.forall_mem_cons.mpr
      ⟨fun b own => vecAway.2 b (named b own),
        fun r mem b own => (away r mem).2 b (named b own)⟩⟩
  have ownedVec : H.Owned m E.vec 24 :=
    h.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩
  have clear (o : Word) (i : Nat) (fit' : o.toNat + i ≤ 24)
      (far : Apart (E.vec + 8#64, 8) (E.vec + o, i)) :
      Clear (moveRanges E out cap os) (E.vec + o) i := by
    have part : Part (E.vec + o, i) (E.vec, 24) := Part.at_ (s := (E.vec, 24)) o i fit'
    exact Clear.apart (r := (E.vec + o, i)) (List.forall_mem_cons.mpr
      ⟨outerS.mono_right (part.trans fixed.inside), List.forall_mem_cons.mpr
        ⟨far, fun r mem => (fixed.apart.mono (E.slots fit r mem)).mono_right part⟩⟩)
  have sep0 : SlotsApart (8#64, 8) (0#64, 8) := by decide
  have sep16 : SlotsApart (8#64, 8) (16#64, 8) := by decide
  have low := clear 0#64 8 (by decide) sep0.spots
  have high := clear 16#64 8 (by decide) sep16.spots
  rw [BitVec.add_zero] at low
  have cond : readLE heap (E.sp + 112#64) 4 = E.closed :=
    (keeps.read (h.work.owned (r := (E.sp + 112#64, 4))
      ⟨S, List.mem_cons_self, fixed.frame.slot 112#64 4 (by decide)⟩)
      (Clear.apart (r := (E.sp + 112#64, 4)) fun r mem => slots r mem _
        (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))).trans
      (h.cells (112#64, 4, E.closed) (by simp [EvalCall.cells]))
  obtain ⟨cells, count, payload⟩ := h.locals fixed keeps
    (fun r mem z own => slots r mem z (List.mem_cons_of_mem _ own)) cond
    fun r mem b own => blocks r mem b (List.mem_append_left _ own)
  obtain ⟨news, trail, own⟩ := h.trail
  refine ⟨cells, count, payload,
    ⟨(keeps.read (ownedVec.head 8 (by decide)) low).trans h.stack.first, end_,
      (keeps.read (ownedVec.field 16 8 (by decide)) high).trans h.stack.stop, fits,
      h.stack.small, h.stack.null, fun i lt => ?_⟩, short,
    (h.work.changes keep inside).perm (order.symm.append_right _), news, trail.next keeps ?_,
    fun b mem => own b (order.mem_iff.mp mem)⟩
  · refine at_iff.mpr ⟨headers i lt, (holds _ (List.getElem_mem lt)).changes keep
      fun r mem b own => blocks r mem b (List.mem_append_right _ (same.mem_iff.mp ?_))⟩
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, own⟩)
  · exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_append_right _ (own _ mem), .refl⟩,
      List.forall_mem_cons.mpr ⟨⟨(E.vec, 24), by simp [EvalCall.ranges], vecEnd E⟩,
        fun r mem => ⟨E.range, by simp [EvalCall.ranges], E.slots fit r mem⟩⟩⟩

end BtcLean.Impl.ISA.X86.Interpreter
