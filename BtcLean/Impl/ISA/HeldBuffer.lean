import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.TaprootSeat

/-!
  # A Go buffer that lies in the frame of its owner

  The Go compiler puts a buffer in the frame of a routine if no pointer to the
  buffer leaves the routine. The slice of the buffer still comes from the heap.
  A callee sees no difference: it may write the buffer and its slice.

  Checked claims:
  * A buffer in the frame meets the needs of a callee whose own stack lies
    below the buffer.
  * The message survives every effect that spares the buffer and its slice.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A callee may write the buffer at `o` and its slice. Both can be in the
heap, or the buffer lies in the frame of the caller. -/
structure HeldBuffer (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop)
    (o ptr cap : Word) (msg : List UInt8) (m : Memory) : Prop where
  /-- The callee may write the buffer. -/
  head : GoOwned p H a I o 40 m
  /-- It may write the slice. -/
  data : GoOwned p H a I ptr cap.toNat m
  /-- The buffer is aligned. -/
  aligned : o.toNat % 8 = 0
  /-- The two objects do not overlap. -/
  apart : DisjointRead o 40 ptr cap.toNat
  /-- A nil slice has no bytes. The method grow replaces such a slice. -/
  nil : ptr = 0 → cap = 0
  /-- The contents. -/
  holds : BufferAt m o ptr cap msg

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g o ptr cap x : Word}
  {cost more off d n k : Nat} {I : Word → Prop} {start first m heap : Memory}
  {rs area : List (Nat × Nat)} {msg next : List UInt8}

/-- The nil address is always in use, so a slice that was free does not start there. -/
theorem slice_nil (free : ∀ i, i < cap.toNat → ¬H.live first (ptr + word i)) (zero : ptr = 0) :
    cap = 0 := by
  by_contra some
  have size : 0 < cap.toNat := by
    by_contra none
    exact some (BitVec.eq_of_toNat_eq (by simpa using none))
  exact free 0 size (by simpa [zero, word] using H.nil first)

/-- Only an empty buffer has a nil slice. -/
theorem HeldBuffer.empty (h : HeldBuffer p H a I o ptr cap msg m) (zero : ptr = 0) : msg = [] := by
  have fits := h.holds.fits
  rw [h.nil zero] at fits
  exact List.length_eq_zero_iff.mp (Nat.le_zero.mp fits)

/-- The buffer after a call that appended to it. -/
theorem HeldBuffer.grow (h : HeldBuffer p H a I o ptr cap msg m) (f : GoFrame p H a g I start m)
    {rs : List (Word × Nat)} (e : GoEffect p C H a.sp rs more m heap)
    (r : Appends p H o ptr cap next m heap) :
    ∃ ptr' cap', HeldBuffer p H a I o ptr' cap' next heap := by
  obtain ⟨ptr', cap', holds, same⟩ := r
  refine ⟨ptr', cap', ?_⟩
  rcases same with ⟨rfl, rfl⟩ | ⟨read, write, free, live⟩
  · exact { h with
      head := h.head.after e.grown
      data := h.data.after e.grown
      holds := holds }
  exact ⟨h.head.after e.grown, .fresh f read write free live, h.aligned, (h.head.miss free).flip,
    slice_nil free, holds⟩

/-- A buffer on the heap is one example. -/
theorem GoBuffer.held (h : GoBuffer p H a I first o ptr cap msg m) :
    HeldBuffer p H a I o ptr cap msg m :=
  ⟨h.head, h.data, h.aligned, h.apart, slice_nil h.newData, h.holds⟩

/-- The buffer at the offset `off` of the frame holds `msg`, and its slice at
`ptr` was free in the memory `first`. -/
def FrameBuffer (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (first : Memory)
    (off : Nat) (ptr cap : Word) (msg : List UInt8) (m : Memory) : Prop :=
  GoLocals.Fresh p H a I first m [(ptr, cap.toNat)] ∧ BufferAt m (a.sp + word off) ptr cap msg

namespace FrameBuffer

/-- The slice is an object of the routine. -/
theorem data (h : FrameBuffer p H a I first off ptr cap msg m) :
    GoOwned p H a I ptr cap.toNat m := (h.1 _ (List.mem_singleton_self _)).1

/-- A part of the frame, as a callee sees it that uses only lower addresses. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.slot (f : GoFrame p H a g I start m)
    (deep : k + d ≤ a.depth) (below : n ≤ k + off) (inner : off + cost ≤ a.top) (even : k % 8 = 0) :
    GoOwned p H (a.callee k d n) I (a.sp + word off) cost m := by
  have frame := f.callee (k := k) (d := d) (top := k + (off + cost)) deep (by omega) even
  have source := Source.slot frame (d := d) (top := n) (off := k + off) (n := cost)
    (Nat.le_refl d) below (by change k + off + cost ≤ k + (off + cost); omega)
  have at_ : (a.callee k d (k + (off + cost))).sp + word (k + off) = a.sp + word off := by
    change a.sp - word k + word (k + off) = _
    rw [show word (k + off) = word k + word off from BitVec.ofNat_add k off, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  rw [at_] at source
  exact ⟨source.1, f.held.high f.held.write inner, source.2.1, source.2.2, f.spare inner⟩

/-- The buffer as a callee sees it that uses only lower addresses. -/
theorem held (h : FrameBuffer p H a I first off ptr cap msg m) (f : GoFrame p H a g I start m)
    (deep : k + d ≤ a.depth) (below : n ≤ k + off) (inner : off + 40 ≤ a.top)
    (even : k % 8 = 0) (whole : off % 8 = 0) :
    HeldBuffer p H (a.callee k d n) I (a.sp + word off) ptr cap msg m where
  head := .slot f deep below inner even
  data := h.data.callee f deep (by omega)
  aligned := by
    have align := f.aligned
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  apart := h.data.frame f inner
  nil := slice_nil (h.1 _ (List.mem_singleton_self _)).2
  holds := h.2

/-- An input misses the buffer and its slice. -/
theorem miss (h : FrameBuffer p H a I first off ptr cap msg m) (f : GoFrame p H a g I start m)
    (inner : off + 40 ≤ a.top) {b : Word} (span : Span I b n) (live : Span (H.live first) b n) :
    Clear (GoBuffer.objects (a.sp + word off) ptr cap) b n := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact f.apart span inner
  exact GoHeap.free_apart (h.1 _ (List.mem_singleton_self _)).2 live

/-- The message survives an effect that spares the buffer and its slice. -/
theorem after (h : FrameBuffer p H a I first off ptr cap msg m) (f : GoFrame p H a g I start m)
    (inner : off + 40 ≤ a.top) {rs : List (Word × Nat)} (e : GoEffect p C H a.sp rs cost m heap)
    (one : Clear rs (a.sp + word off) 40) (two : Clear rs ptr cap.toNat) :
    FrameBuffer p H a I first off ptr cap msg heap := by
  have old := h.2
  have keep (k : Nat) (fits : k + 8 ≤ 40) :
      readLE heap (a.sp + word off + word k) 8 = readLE m (a.sp + word off + word k) 8 :=
    e.read ((f.slot inner).field k 8 fits) (one.field k 8 fits)
  have zero := keep 0 (by decide)
  rw [show a.sp + word off + word 0 = a.sp + word off from BitVec.add_zero _] at zero
  have part : (word msg.length).toNat ≤ cap.toNat := old.length.trans_le old.fits
  refine ⟨fun r mem => ?_, {
    base := zero.trans old.base
    size := (keep 8 (by decide)).trans old.size
    room := (keep 16 (by decide)).trans old.room
    unread := (keep 24 (by decide)).trans old.unread
    fits := old.fits
    small := old.small
    bytes := (e.argument ⟨by have := h.data.safe.1; omega, fun i hi => h.data.safe.2 i (by omega)⟩
      fun r mem i hi => two r mem i (by omega)).trans old.bytes }⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨h.data.after e.grown, (h.1 _ (List.mem_singleton_self _)).2⟩

/-- The buffer after a call that appended to it. -/
theorem grow (h : FrameBuffer p H a I first off ptr cap msg m) (f : GoFrame p H a g I start m)
    (past : H.Grown cost first m) {rs : List (Word × Nat)}
    (e : GoEffect p C H a.sp rs more m heap)
    (r : Appends p H (a.sp + word off) ptr cap next m heap) :
    ∃ ptr' cap', FrameBuffer p H a I first off ptr' cap' next heap := by
  obtain ⟨ptr', cap', holds, same⟩ := r
  refine ⟨ptr', cap', fun r mem => ?_, holds⟩
  obtain rfl := List.mem_singleton.mp mem
  rcases same with ⟨rfl, rfl⟩ | ⟨read, write, free, live⟩
  · exact ⟨h.data.after e.grown, (h.1 _ (List.mem_singleton_self _)).2⟩
  exact ⟨.fresh f read write free live, fun i hi was => free i hi (past.live _ was)⟩

end FrameBuffer

end BtcLean.Impl.ISA
