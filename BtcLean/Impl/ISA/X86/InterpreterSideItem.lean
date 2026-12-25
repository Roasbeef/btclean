import BtcLean.Impl.ISA.X86.InterpreterRegrown
import BtcLean.Impl.ISA.X86.InterpreterResume

/-!
  # An element of the alternative stack as a source on x86-64

  OP_FROMALTSTACK copies an element to the main stack. The element lies in
  blocks that a push to the main stack does not touch.

  Checked claims:
  * `SideItem.later`: the element is unchanged as long as the handler only
    works on the main stack.
  * `SideItem.insert`: the growing insertion can copy it.
  * `Between.sideItem`: the top of the alternative stack is such an element.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out item ptr : Word} {E : EvalCall}
  {mine side temp : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows front : List StackRow} {row : StackRow} {s : ExecState} {L : Layout}

/-- The vector at `item` and its block belong to the blocks `side`, not
to the main stack. -/
structure SideItem {p : Permissions} (H : Heap (Data p)) (start : Memory) (E : EvalCall)
    (side : List (Word × Nat)) (item ptr : Word) (c : Nat) (bytes : List UInt8) : Prop where
  /-- The vector at the start of the handler. -/
  source : ByteVector start item ptr c bytes
  /-- Its header is in a block. -/
  header : ∃ b ∈ side, Part (item, 24) b
  /-- So are its contents. -/
  contents : ∀ b ∈ scriptBlocks ptr c, b ∈ side
  /-- These blocks are in use. -/
  owned : ∀ b ∈ side, H.Owned start b.1 b.2
  /-- The handler does not change them. -/
  away : ∀ r ∈ E.ranges, ∀ b ∈ side, Apart r b

/-- The blocks of the element are apart from all blocks of the handler. -/
theorem SideItem.apart (i : SideItem H start E side item ptr c bytes)
    (h : Stage H S base start E (side ++ mine) k m n old room last out cap rows temp) :
    ∀ b ∈ stageBlocks old room out cap rows temp,
      Apart b (item, 24) ∧ Apart b (ptr, bytes.length) := by
  have pairs := (List.pairwise_append.mp h.work.apart).2.2
  obtain ⟨q, own, part⟩ := i.header
  refine fun b mem => ⟨(pairs b mem q (List.mem_append_left _ own)).mono_right part, ?_⟩
  by_cases none : bytes = []
  · intro x _ hit
    rw [none] at hit
    exact absurd hit (Nat.not_lt_zero _)
  · obtain ⟨z, own, part⟩ := i.source.inside none
    exact (pairs b mem z
      (List.mem_append_left _ (i.contents z own))).mono_right part

/-- The shared stack is apart from the element as well. -/
theorem SideItem.outer (i : SideItem H start E side item ptr c bytes)
    (h : Stage H S base start E (side ++ mine) k m n old room last out cap rows temp) :
    Apart S (item, 24) ∧ Apart S (ptr, bytes.length) := by
  obtain ⟨q, own, part⟩ := i.header
  refine ⟨((h.work.away q (List.mem_append_right _ (List.mem_append_left _ own))).mono part).symm,
    ?_⟩
  by_cases none : bytes = []
  · intro x _ hit
    rw [none] at hit
    exact absurd hit (Nat.not_lt_zero _)
  · obtain ⟨z, own, part⟩ := i.source.inside none
    exact ((h.work.away z (List.mem_append_right _
      (List.mem_append_left _ (i.contents z own)))).mono part).symm

/-- The element after some steps of the handler. -/
theorem SideItem.later (i : SideItem H start E side item ptr c bytes)
    (h : Stage H S base start E (side ++ mine) k m n old room last out cap rows temp) :
    ByteVector m item ptr c bytes := by
  obtain ⟨news, trail, -⟩ := h.trail
  obtain ⟨q, own, part⟩ := i.header
  exact i.source.keeps trail.keeps (fun j lt => (i.owned q own).hit (part _ (hits_offset lt)))
    (fun b mem => i.owned b (i.contents b mem)) (fun r mem => (i.away r mem q own).mono_right part)
    fun r mem b mem' => i.away r mem b (i.contents b mem')

/-- The element can be read. -/
theorem SideItem.spans (i : SideItem H start E side item ptr c bytes)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E (side ++ mine) k m n old room last out cap rows temp) :
    UserSpan p.readable item 24 ∧ UserSpan p.readable ptr bytes.length := by
  obtain ⟨q, own, part⟩ := i.header
  refine ⟨fixed.ses.readable h.work (r := (item, 24)) ⟨q, List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_append_left _ own)), part⟩ (by decide : 24 < 2 ^ 47), ?_⟩
  by_cases none : bytes = []
  · have := ptr.isLt
    exact ⟨by rw [none, List.length_nil]; omega, fun i lt => by simp [none] at lt⟩
  · obtain ⟨z, own, part⟩ := i.source.inside none
    have := i.source.fits
    have := i.source.small
    exact fixed.ses.readable h.work (r := (ptr, bytes.length)) ⟨z, List.mem_cons_of_mem _
      (List.mem_append_right _
      (List.mem_append_left _ (i.contents z own))), part⟩ (by dsimp only; omega)

/-- The growing insertion can copy the element. -/
theorem SideItem.insert (i : SideItem H start E side item ptr c bytes)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E (side ++ mine) k m n old room last out cap rows temp) :
    Item p H S E m out cap item ptr c bytes := by
  obtain ⟨header, contents⟩ := i.spans fixed h
  obtain ⟨far, away⟩ := i.outer h
  have low : Part (growRange (E.sp - 112#64)) S := by
    have := E.slots (os := growSlots) (by decide)
    rw [growSlots_spots] at this
    exact (this _ (List.mem_singleton_self _)).trans fixed.frame.inside
  have clear : ∀ r ∈ growRanges (E.sp - 112#64) E.vec out cap,
      Apart r (item, 24) ∧ Apart r (ptr, bytes.length) := by
    refine List.forall_mem_cons.mpr ⟨⟨far.mono low, away.mono low⟩, List.forall_mem_cons.mpr
      ⟨⟨far.mono fixed.inside, away.mono fixed.inside⟩, fun r mem => i.apart h r ?_⟩⟩
    simp [stageBlocks, stackBlocks, mem]
  obtain ⟨q, own, part⟩ := i.header
  refine ⟨i.later h, span_part header (Part.head (by decide)) (by decide : 16 < 2 ^ 47), contents,
    h.work.owned (r := (item, 24)) ⟨q, List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_left _ own)), part⟩,
    away, ?_, fun r mem => (clear r mem).1, fun r mem => (clear r mem).2⟩
  by_cases none : bytes = []
  · exact fun i lt => by simp [none] at lt
  · obtain ⟨z, own, part⟩ := i.source.inside none
    exact h.work.owned (r := (ptr, bytes.length)) ⟨z, List.mem_cons_of_mem _
      (List.mem_append_right _
      (List.mem_append_left _ (i.contents z own))), part⟩

/-- The top of the alternative stack. -/
theorem Between.sideItem (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k m s L) (rows : L.altRows = front ++ [row]) :
    SideItem H m ((E.during s L).owning L.blocks) L.altBlocks (nextPlace L.altOut front) row.ptr
      row.cap row.bytes := by
  have fits := h.alt.fits
  have at_ := h.alt.rows front.length (by simp [rows])
  have same : L.altRows[front.length]'(by simp [rows]) = row := by simp [rows]
  rw [same] at at_
  rw [rows, List.length_append, List.length_singleton] at fits
  obtain ⟨b, mem, part⟩ := h.alt.header (i := front.length) (by omega)
  exact ⟨at_, ⟨b, List.mem_append_left _ mem, part⟩, fun q mem => row_block (by simp [rows]) mem,
    fun b mem => Heap.block_owned (h.stage.work.live b
      (List.mem_append_right _ (List.mem_append_left _ mem))),
    h.altApart fixed fun _ own => .inl own⟩

end BtcLean.Impl.ISA.X86.Interpreter
