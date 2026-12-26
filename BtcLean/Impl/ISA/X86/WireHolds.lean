import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.GoGiftFrame
import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.WirePort

/-!
  # The bytes that a Go writer already has on x86-64

  A digest keeps its place. A buffer may move its bytes to a new allocation,
  so the ranges behind the writer depend on the memory. Every new range was
  free before the call that allocated it.

  Checked claims:
  * The writer keeps its bytes across steps that spare its ranges.
  * After a write the routine owns the new ranges. Each of them is an old range
    or was free before the write.
-/

namespace BtcLean.Impl.ISA.X86.Wire.Port

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The writer holds the bytes `msg`, and a routine with the stack area `a` may
write the ranges behind it. -/
def Holds (w : Port) (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop)
    (msg : List UInt8) (m : Memory) : Prop :=
  match w.kind with
  | .digest => GoSink p H a I w.sink msg m
  | .buffer _ _ base => (∃ cost, H.Grown cost base m) ∧
      ∃ ptr cap, GoBuffer p H a I base w.sink ptr cap msg m

/-- Some steps from `m` to `heap` left the bytes `msg` in the writer. -/
def Took (w : Port) (p : Permissions) (H : GoHeap) (msg : List UInt8) (m heap : Memory) : Prop :=
  match w.kind with
  | .digest => ShaStream.At heap w.sink msg
  | .buffer .. => Appends p H w.sink (readLE m w.sink 8) (readLE m (w.sink + 16) 8) msg m heap

/-- Everything in use before the buffer was allocated is still in use. -/
def Past (w : Port) (H : GoHeap) (m : Memory) : Prop :=
  match w.kind with
  | .digest => True
  | .buffer _ _ base => ∃ cost, H.Grown cost base m

variable {w : Port} {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g o : Word}
  {I J : Word → Prop} {start m heap next : Memory} {msg out : List UInt8}
  {rs : List (Word × Nat)} {cost more k d top n : Nat}

/-- The routine may write every range behind the writer. -/
theorem Holds.owned (h : w.Holds p H a I msg m) : ∀ r ∈ w.parts m, GoOwned p H a I r.1 r.2 m := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · intro r mem
    obtain rfl := List.mem_singleton.mp mem
    exact h.toGoOwned
  obtain ⟨-, ptr, cap, h⟩ := h
  dsimp only [parts]
  rw [h.holds.base, h.holds.room]
  exact List.forall_mem_cons.mpr ⟨h.head, List.forall_mem_singleton.mpr h.data⟩

/-- The writer after no step. -/
theorem Holds.took (h : w.Holds p H a I msg m) : w.Took p H msg m m := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · exact h.stream
  obtain ⟨-, ptr, cap, h⟩ := h
  exact ⟨ptr, cap, h.holds, .inl ⟨h.holds.base.symm, h.holds.room.symm⟩⟩

/-- The memory grew since the allocation of the buffer. -/
theorem Holds.past (h : w.Holds p H a I msg m) : w.Past H m := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · trivial
  exact h.1

/-- A read of unchanged bytes. -/
private theorem read_same {b : Word} (n : Nat)
    (same : ∀ i, i < n → heap (b + word i) = m (b + word i)) : readLE heap b n = readLE m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun i hi => same i (by omega)]
    exact congrArg (fun q : BitVec 8 => readLE m b n ||| (q.zeroExtend 64 <<< (8 * n)))
      (same n (Nat.lt_succ_self n))

/-- A buffer with the same bytes holds the same message. -/
private theorem buffer_same {ptr cap : Word} (h : BufferAt m o ptr cap msg)
    (head : ∀ i, i < 40 → heap (o + word i) = m (o + word i))
    (data : ∀ i, i < cap.toNat → heap (ptr + word i) = m (ptr + word i)) :
    BufferAt heap o ptr cap msg := by
  have keep (off : Nat) (fits : off + 8 ≤ 40) :
      readLE heap (o + word off) 8 = readLE m (o + word off) 8 :=
    read_same 8 fun i hi => by
      have := head (off + i) (by omega)
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have zero := keep 0 (by decide)
  rw [show o + word 0 = o from BitVec.add_zero _] at zero
  have len := h.length
  exact {
    base := zero.trans h.base
    size := (keep 8 (by decide)).trans h.size
    room := (keep 16 (by decide)).trans h.room
    unread := (keep 24 (by decide)).trans h.unread
    fits := h.fits
    small := h.small
    bytes := by
      refine Eq.trans ?_ h.bytes
      unfold ShaReply.argument
      congr 1
      funext i
      have lt := i.isLt
      exact congrArg UInt8.ofBitVec (data i (by have := h.fits; omega)) }

/-- The writer after steps that keep its status and its bytes. -/
private theorem Holds.keep (h : w.Holds p H a I msg m)
    (own : ∀ r ∈ w.parts m, GoOwned p H a I r.1 r.2 heap) (past : w.Past H heap)
    (same : ∀ r ∈ w.parts m, ∀ i, i < r.2 → heap (r.1 + word i) = m (r.1 + word i)) :
    w.Holds p H a I msg heap ∧ w.parts heap = w.parts m ∧ w.Took p H msg m heap := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · have stream := GoSink.stream_same h.stream (same _ (.head _))
    exact ⟨⟨own _ (.head _), h.aligned, stream⟩, rfl, stream⟩
  obtain ⟨-, ptr, cap, h⟩ := h
  dsimp only [parts] at own same ⊢
  rw [h.holds.base, h.holds.room] at own same
  have holds := buffer_same h.holds (same _ (.head _)) (same _ (.tail _ (.head _)))
  rw [h.holds.base, h.holds.room, holds.base, holds.room]
  refine ⟨⟨past, ptr, cap, { h with
    head := own _ (.head _)
    data := own _ (.tail _ (.head _))
    holds := holds }⟩, rfl, ptr, cap, holds, .inl ⟨h.holds.base.symm, h.holds.room.symm⟩⟩

/-- The writer after steps that spare its ranges. -/
theorem Holds.after (h : w.Holds p H a I msg m) (e : GoEffect p C H a.sp rs cost m heap)
    (spare : ∀ r ∈ w.parts m, Clear rs r.1 r.2) :
    w.Holds p H a I msg heap ∧ w.parts heap = w.parts m ∧ w.Took p H msg m heap := by
  refine h.keep (fun r mem => (h.owned r mem).after e.grown) ?_ fun r mem i hi =>
    e.kept _ ((h.owned r mem).safe.2 i hi) fun q one => spare r mem q one i hi
  have past := h.past
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · trivial
  exact ⟨_, past.choose_spec.trans e.grown⟩

/-- The writer after the routine gave an object back. -/
theorem Holds.gifted (h : w.Holds p H a I msg m) (e : GoGift p C H a.sp o n [] cost m heap)
    (away : ∀ r ∈ w.parts m, DisjointRead o n r.1 r.2) (past : w.Past H next)
    (free : ∀ i, i < n → ¬H.live next (o + word i)) :
    w.Holds p H a I msg heap ∧ w.parts heap = w.parts m := by
  have two := h.keep (heap := heap) (fun r mem => by
    have own := h.owned r mem
    exact { own with
      safe := ⟨own.safe.1, fun i hi => ⟨e.live _ (own.safe.2 i hi).live (away r mem i hi),
        (own.safe.2 i hi).user, (own.safe.2 i hi).high⟩⟩ }) ?_ fun r mem i hi =>
    e.kept _ ((h.owned r mem).safe.2 i hi) (away r mem i hi) fun _ mem => by cases mem
  · exact ⟨two.1, two.2.1⟩
  have now := h.past
  obtain ⟨tab, d, owns, _ | ⟨fee, most, base⟩⟩ := w
  · trivial
  obtain ⟨early, was⟩ := past
  obtain ⟨late, is⟩ := now
  refine ⟨late + cost, fun x l => e.live x (is.live x l) ?_, by
    have := is.room
    have := e.room
    omega⟩
  by_contra! inside
  have bad := free _ inside
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad (was.live x l)

/-- The writer as a callee sees it. -/
theorem Holds.callee (h : w.Holds p H a I msg m) (f : GoFrame p H a g J start m)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    w.Holds p H (a.callee k d top) I msg m := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · exact ⟨h.toGoOwned.callee f deep fits, h.aligned, h.stream⟩
  obtain ⟨past, ptr, cap, h⟩ := h
  exact ⟨past, ptr, cap, { h with
    head := h.head.callee f deep fits
    data := h.data.callee f deep fits }⟩

/-- The writer after a write. -/
theorem Holds.grow (h : w.Holds p H a I msg m) (f : GoFrame p H a g I start m)
    (e : GoEffect p C H a.sp rs cost m heap) (t : w.Took p H out m heap) :
    w.Holds p H a I out heap := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · exact ⟨h.toGoOwned.after e.grown, h.aligned, t⟩
  obtain ⟨⟨before, past⟩, ptr, cap, h⟩ := h
  dsimp only [Took] at t
  rw [h.holds.base, h.holds.room] at t
  exact ⟨⟨_, past.trans e.grown⟩, h.grow f past e t⟩

/-- Each range behind the writer is an old one or was free before the steps. -/
theorem Took.fresh (t : w.Took p H msg m heap) :
    ∀ r ∈ w.parts heap, r ∈ w.parts m ∨ ∀ i, i < r.2 → ¬H.live m (r.1 + word i) := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · exact fun r mem => .inl mem
  obtain ⟨ptr', cap', holds, same⟩ := t
  dsimp only [parts]
  rw [holds.base, holds.room]
  refine List.forall_mem_cons.mpr ⟨.inl (.head _), List.forall_mem_singleton.mpr ?_⟩
  rcases same with ⟨rfl, rfl⟩ | ⟨-, -, free, -⟩
  · exact .inl (.tail _ (.head _))
  exact .inr free

/-- Later steps kept the bytes in their place. -/
theorem Took.stay (t : w.Took p H msg m heap) (h : w.Holds p H a I msg next)
    (same : w.parts next = w.parts heap) : w.Took p H msg m next := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · exact h.stream
  obtain ⟨ptr, cap, holds, old⟩ := t
  obtain ⟨-, ptr', cap', h⟩ := h
  dsimp only [parts] at same
  rw [holds.base, holds.room, h.holds.base, h.holds.room] at same
  obtain ⟨rfl, size⟩ := Prod.mk.inj (List.cons.inj (List.cons.inj same).2).1
  obtain rfl := BitVec.eq_of_toNat_eq size
  refine ⟨ptr', cap', h.holds, old.imp_right fun ⟨read, write, free, _⟩ => ⟨read, write, free, ?_⟩⟩
  exact fun i hi => (h.data.safe.2 i hi).live

/-- Two groups of steps in a row. -/
theorem Took.trans (h : w.Took p H msg m heap) (t : w.Took p H out heap next)
    (first : H.Grown cost m heap) (second : H.Grown more heap next) : w.Took p H out m next := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most, base⟩⟩ := w
  · exact t
  obtain ⟨ptr, cap, holds, old⟩ := h
  obtain ⟨ptr', cap', holds', new⟩ := t
  refine ⟨ptr', cap', holds', ?_⟩
  rw [holds.base, holds.room] at new
  rcases new with ⟨rfl, rfl⟩ | ⟨read, write, free, live⟩
  · rcases old with same | ⟨read, write, free, live⟩
    · exact .inl same
    exact .inr ⟨read, write, free, fun i hi => second.live _ (live i hi)⟩
  exact .inr ⟨read, write, fun i hi was => free i hi (first.live _ was), live⟩

end BtcLean.Impl.ISA.X86.Wire.Port
