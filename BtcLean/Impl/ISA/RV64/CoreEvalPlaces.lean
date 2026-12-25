import BtcLean.Impl.ISA.RV64.CoreEvalBody
import BtcLean.Impl.ISA.RV64.CoreEvalLoaded

/-!
  # Where a stack opcode copies from and to on RV64

  Checked claims:
  * `Source.row`: every element of the stack can be copied.
  * `Loaded.source`: the header of an element or of a vector in the frame
    can be read and names readable contents.
  * `Loaded.target`: the unused header slot after the top, or an unused
    vector slot in the frame, can be written without other effects.
  * `Loaded.targetCell`: the opcode of the handler stays in the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out a src D o : Word} {E : EvalCall}
  {mine more rs : List (Word × Nat)} {k n i room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare}

/-- The header at `src` belongs to an element or to a vector in the frame,
whose contents `bytes` start at `a`. -/
def Source (E : EvalCall) (out : Word) (rows : List StackRow) (vs : List Spare) (src a : Word)
    (bytes : List UInt8) : Prop :=
  (∃ i, ∃ lt : i < rows.length,
    src = out + word (24 * i) ∧ rows[i].ptr = a ∧ rows[i].bytes = bytes) ∨
    ∃ v ∈ vs, src = E.sp + v.slot ∧ v.ptr = a ∧ v.bytes = bytes

/-- An element of the stack can be copied. -/
theorem Source.row {E : EvalCall} {out : Word} {rows : List StackRow} {vs : List Spare}
    {row : StackRow} (i : Nat) (get : rows[i]? = some row) :
    Source E out rows vs (out + word (24 * i)) row.ptr row.bytes := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp get
  exact .inl ⟨i, lt, rfl, by rw [eq], by rw [eq]⟩

/-- The slot at `D` can take a new header. It is a free slot for a vector in
the frame, or the slot after the top of the stack. -/
def Target (E : EvalCall) (out : Word) (cap : Nat) (rows : List StackRow) (vs : List Spare)
    (D : Word) : Prop :=
  (∃ o, (o, 24) ∈ spareSlots ∧ (o, 24) ∉ vs.map Spare.header ∧ D = E.sp + o) ∨
    rows.length < cap ∧ D = nextPlace out rows

/-- What the code reads from a source. -/
theorem Loaded.source (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start cell E) (s : Source E out rows vs src a bytes)
    (short : bytes.length ≤ 520) :
    readLE m src 8 = a ∧ readLE m (src + 8#64) 8 = a + word bytes.length ∧
      ShaReply.argument m a (word bytes.length) = bytes ∧
      (bytes.length ≠ 0 → Span p.readable a bytes.length ∧ Apart S (a, bytes.length)) := by
  have access {c : Nat} (v : ByteVector m src a c bytes)
      (own : ∀ b ∈ scriptBlocks a c, b ∈ stageBlocks old room out cap rows
        (more ++ vs.flatMap Spare.blocks)) (some : bytes.length ≠ 0) :
      Span p.readable a bytes.length ∧ Apart S (a, bytes.length) := by
    obtain ⟨b, mem, part⟩ := v.inside (fun nil => some (by rw [nil]; rfl))
    have mem' := List.mem_append_left mine (own b mem)
    exact ⟨fixed.ses.readable h.stage.work (r := (a, bytes.length))
      ⟨b, List.mem_cons_of_mem _ mem', part⟩,
      ((h.stage.work.away b mem').mono part).symm⟩
  rcases s with ⟨i, lt, rfl, rfl, rfl⟩ | ⟨v, mem, rfl, rfl, rfl⟩
  · have at_ := h.stage.stack.rows i lt
    exact ⟨at_.first, at_.last, at_.data, access at_ fun b own => List.mem_append_right _
      (List.mem_append_left _ (row_block (List.getElem_mem lt) own))⟩
  · have at_ := h.vecs v mem
    exact ⟨at_.first, at_.last, at_.data, access at_ fun b own => List.mem_append_right _
      (List.mem_append_right _ (Loaded.own mem b own))⟩

/-- The header of a source can be read. -/
theorem Loaded.sourceHeader
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start cell E) (s : Source E out rows vs src a bytes) :
    Span p.readable src 24 := by
  rcases s with ⟨i, lt, rfl, -, -⟩ | ⟨v, mem, rfl, -, -⟩
  · simpa using (h.stage.body fixed).read i 1 one_pos (by have := h.stage.stack.fits; omega)
  · exact span_part fixed.ses.read (fixed.frame.slot _ 24 (Spare.fit (h.slots v mem)))
      ⟨_, fixed.ses.last⟩

/-- A new header can be written to a target. -/
theorem Loaded.targetWrite
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start cell E) (t : Target E out cap rows vs D) :
    Span p.writable D 24 := by
  rcases t with ⟨o, mem, -, rfl⟩ | ⟨some, rfl⟩
  · exact (fixed.frame.room fixed.ses).own _ 24 (spare_slot mem)
  · simpa [nextPlace] using (h.stage.body fixed).write rows.length 1 one_pos (by omega)

/-- This keeps the state. -/
theorem Loaded.target
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start cell E) (t : Target E out cap rows vs D)
    (keep : Changes ((D, 24) :: spots E.sp callSlots) m heap) :
    Loaded H S base start E mine k heap n old room last out cap rows vs more := by
  have call (o : Word × Nat) (mem : o ∈ callSlots) (z : Word × Nat)
      (own : z ∈ vs.map Spare.header) : SlotsApart o z := by
    obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
    exact call_spare o mem _ (h.slots v own')
  rcases t with ⟨o, mem, free, rfl⟩ | ⟨some, rfl⟩
  · refine h.changes (os := (o, 24) :: callSlots) fixed keep rfl
      (List.forall_mem_cons.mpr ⟨fun z own => ?_, call⟩)
      (List.forall_mem_cons.mpr ⟨spare_state _ mem, call_state⟩)
      (List.forall_mem_cons.mpr ⟨spare_fit _ mem, call_fit⟩)
    have differ : (o, 24) ≠ z := fun eq => free (eq ▸ own)
    obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
    exact spare_apart _ mem _ (h.slots v own') differ
  · obtain ⟨mem, part, -⟩ := nextPlace_inside h.stage some
    obtain ⟨outer, others⟩ := nextPlace_apart h.stage some
    refine h.keeps fixed (h.stage.placed fixed some keep call_state call_fit) (.changes keep ?_)
      (List.forall_mem_cons.mpr ⟨fun v own => ?_, fun r mem v own => ?_⟩)
      (List.forall_mem_cons.mpr ⟨fun b own => others b ?_, fun r mem => ?_⟩)
    · exact List.forall_mem_cons.mpr ⟨h.stage.work.owned (r := (nextPlace out rows, 24))
        ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩,
        fixed.frame.owned h.stage.work call_fit⟩
    · exact outer.mono_right (fixed.frame.slot _ 24 (Spare.fit (h.slots v own)))
    · obtain ⟨o, own', rfl⟩ := List.mem_map.mp mem
      exact (call o own' _ (List.mem_map_of_mem own)).spots
    · simp only [List.mem_append]
      exact .inr (.inr (.inr own))
    · exact h.away ((E.slots call_fit r mem).trans fixed.frame.inside)

/-- A header that has been written there survives calls and the copy of the
contents. -/
theorem Loaded.targetRead
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start cell E) (t : Target E out cap rows vs D)
    (keep : Changes rs m heap) (inside : ∀ r ∈ rs, r ∈ spots E.sp callSlots ∨ r ∈ more)
    (o : Word) (i : Nat) (fit : o.toNat + i ≤ 24) :
    readLE heap (D + o) i = readLE m (D + o) i := by
  rcases t with ⟨z, mem, -, rfl⟩ | ⟨some, rfl⟩
  · have part : Part (E.sp + z + o, i) (E.sp + z, 24) := Part.at_ (s := (E.sp + z, 24)) o i fit
    refine keep.read (Clear.apart (r := (E.sp + z + o, i)) fun r own => ?_)
    refine Apart.mono_right ?_ part
    rcases inside r own with own | own
    · obtain ⟨q, own', rfl⟩ := List.mem_map.mp own
      exact (call_spare q own' _ mem).spots
    · exact (h.stage.tempAway (List.mem_append_left _ own)).mono_right
        (fixed.frame.slot _ 24 (spare_slot mem))
  · exact h.stage.placeRead some keep (fun r own => (inside r own).imp
      (fun own => (E.slots call_fit r own).trans fixed.frame.inside)
      (List.mem_append_left _)) o i fit

/-- The opcode in the frame survives these steps as well. -/
theorem Loaded.targetCell
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start cell E) (t : Target E out cap rows vs D)
    (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, r = (D, 24) ∨ r ∈ spots E.sp callSlots ∨ r ∈ more) :
    readLE heap (E.sp + 204#64) 4 = readLE m (E.sp + 204#64) 4 := by
  refine keep.read (Clear.apart (r := (E.sp + 204#64, 4)) fun r own => ?_)
  rcases inside r own with rfl | own | own
  · rcases t with ⟨z, mem, -, rfl⟩ | ⟨some, rfl⟩
    · exact (spare_cell _ mem).spots
    · exact (nextPlace_apart h.stage some).1.mono_right (fixed.frame.slot 204#64 4 (by decide))
  · obtain ⟨q, own', rfl⟩ := List.mem_map.mp own
    exact (call_cell q own').spots
  · exact (h.stage.tempAway (List.mem_append_left _ own)).mono_right
      (fixed.frame.slot 204#64 4 (by decide))

end BtcLean.Impl.ISA.RV64.CoreEval
