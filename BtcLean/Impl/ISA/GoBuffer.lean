import BtcLean.Impl.ISA.BufferAt
import BtcLean.Impl.ISA.GoLocals

/-!
  # A Go buffer that a routine allocated

  The routine allocates the buffer, and each call that appends to it may also
  allocate a larger slice. Both objects were free when the routine started, so
  its caller sees neither of them.

  Checked claims:
  * The buffer survives every effect that spares its two objects.
  * After a call that appends to the buffer, the routine again owns both
    objects.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A buffer at `o` with its slice, both allocated since the memory `first`. -/
structure GoBuffer (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop)
    (first : Memory) (o ptr cap : Word) (msg : List UInt8) (m : Memory) : Prop where
  /-- The routine owns the buffer. -/
  head : GoOwned p H a I o 40 m
  /-- It owns the slice. -/
  data : GoOwned p H a I ptr cap.toNat m
  /-- The buffer is aligned. -/
  aligned : o.toNat % 8 = 0
  /-- The two objects do not overlap. -/
  apart : DisjointRead o 40 ptr cap.toNat
  /-- The buffer was free at the start. -/
  newHead : ∀ i, i < 40 → ¬H.live first (o + word i)
  /-- The slice was free at the start. -/
  newData : ∀ i, i < cap.toNat → ¬H.live first (ptr + word i)
  /-- The contents. -/
  holds : BufferAt m o ptr cap msg

/-- After a call the buffer at `o` holds `msg`. The slice is the old one or a
new allocation. -/
def Appends (p : Permissions) (H : GoHeap) (o ptr cap : Word) (msg : List UInt8)
    (m heap : Memory) : Prop :=
  ∃ ptr' cap' : Word, BufferAt heap o ptr' cap' msg ∧ (ptr' = ptr ∧ cap' = cap ∨
    Span p.readable ptr' cap'.toNat ∧ Span p.writable ptr' cap'.toNat ∧
      (∀ i, i < cap'.toNat → ¬H.live m (ptr' + word i)) ∧
      ∀ i, i < cap'.toNat → H.live heap (ptr' + word i))

namespace GoBuffer

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g o ptr cap : Word}
  {cost more : Nat} {I : Word → Prop} {start first m heap : Memory} {rs : List (Word × Nat)}
  {msg next : List UInt8}

/-- The two objects of the buffer. -/
abbrev objects (o ptr cap : Word) : List (Word × Nat) := [(o, 40), (ptr, cap.toNat)]

/-- Both objects are fresh. -/
theorem fresh (h : GoBuffer p H a I first o ptr cap msg m) :
    GoLocals.Fresh p H a I first m (objects o ptr cap) := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨h.head, h.newHead⟩
  exact ⟨h.data, h.newData⟩

/-- The buffer after an effect that spares both objects. -/
theorem after (h : GoBuffer p H a I first o ptr cap msg m) (e : GoEffect p C H a.sp rs cost m heap)
    (one : Clear rs o 40) (two : Clear rs ptr cap.toNat) :
    GoBuffer p H a I first o ptr cap msg heap where
  head := h.head.after e.grown
  data := h.data.after e.grown
  aligned := h.aligned
  apart := h.apart
  newHead := h.newHead
  newData := h.newData
  holds := by
    have keep (off : Nat) (fits : off + 8 ≤ 40) :
        readLE heap (o + word off) 8 = readLE m (o + word off) 8 :=
      e.read (h.head.safe.field off 8 fits) (one.field off 8 fits)
    have zero := keep 0 (by decide)
    rw [show o + word 0 = o from BitVec.add_zero _] at zero
    have len := h.holds.length
    have part : (word msg.length).toNat ≤ cap.toNat := len.trans_le h.holds.fits
    exact {
      base := zero.trans h.holds.base
      size := (keep 8 (by decide)).trans h.holds.size
      room := (keep 16 (by decide)).trans h.holds.room
      unread := (keep 24 (by decide)).trans h.holds.unread
      fits := h.holds.fits
      small := h.holds.small
      bytes := by
        refine (e.argument ?_ ?_).trans h.holds.bytes
        · exact ⟨by have := h.data.safe.1; omega, fun i hi => h.data.safe.2 i (by omega)⟩
        exact fun r mem i hi => two r mem i (by omega) }

/-- The buffer after a call that appended to it. -/
theorem grow (h : GoBuffer p H a I first o ptr cap msg m) (f : GoFrame p H a g I start m)
    (past : H.Grown cost first m)
    (e : GoEffect p C H a.sp rs more m heap) (r : Appends p H o ptr cap next m heap) :
    ∃ ptr' cap', GoBuffer p H a I first o ptr' cap' next heap := by
  obtain ⟨ptr', cap', holds, same⟩ := r
  refine ⟨ptr', cap', ?_⟩
  rcases same with ⟨rfl, rfl⟩ | ⟨read, write, free, live⟩
  · exact { h with
      head := h.head.after e.grown
      data := h.data.after e.grown
      holds := holds }
  exact {
    head := h.head.after e.grown
    data := {
      read := read
      write := write
      safe := ⟨read.1, fun i hi => GoHeap.fresh_safe f.used.whole (free i hi) (live i hi)⟩
      off := ⟨read.1, fun i hi => f.used.free_off f.held (free i hi)⟩
      apart := fun x mem => by
        by_contra! inside
        have bad := free _ inside
        rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
          BitVec.sub_add_cancel] at bad
        exact bad (f.safe x mem).live }
    aligned := h.aligned
    apart := (h.head.miss free).flip
    newHead := h.newHead
    newData := fun i hi was => free i hi (past.live _ was)
    holds := holds }

/-- The buffer as seen by a callee at the same stack pointer. -/
theorem enter (h : GoBuffer p H a I first o ptr cap msg m) (f : GoFrame p H a g I start m)
    {d top : Nat} (deep : d ≤ a.depth) (fits : top ≤ a.top) :
    GoBuffer p H ⟨a.sp, d, top⟩ I first o ptr cap msg m :=
  { h with
    head := h.head.enter f deep fits
    data := h.data.enter f deep fits }

/-- Bytes in use at the start miss both objects. -/
theorem miss (h : GoBuffer p H a I first o ptr cap msg m) {b : Word} {n : Nat}
    (live : Span (H.live first) b n) : Clear (objects o ptr cap) b n := by
  intro r mem i hi
  by_contra! inside
  have bad := (h.fresh r mem).2 _ inside
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm r.1,
    BitVec.sub_add_cancel] at bad
  exact bad (live.2 i hi)

end GoBuffer

end BtcLean.Impl.ISA
