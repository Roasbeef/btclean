import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.GoSource

/-!
  # The BIP341 signature hash between two calls

  After the function has allocated its buffer, it alternates between short
  blocks and calls that append to the buffer. Between two calls it relies on
  its frame and on the message so far.

  Checked claims:
  * A store to the frame keeps the message.
  * A call that appends to the buffer extends the message and keeps the known
    words of the frame.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame and the buffer at `o` that holds `msg`. -/
structure Seat (C : GoAssert) (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word)
    (I : Word → Prop) (start : Memory) (area : List (Nat × Nat)) (o : Word) (l : Fields)
    (cost : Nat) (msg : List UInt8) (m : Memory) : Prop where
  /-- The frame. -/
  locals : GoLocals C p H a g I start start area l cost m
  /-- The buffer. -/
  buffer : ∃ ptr cap, GoBuffer p H a I start o ptr cap msg m

namespace Seat

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g o w x b : Word}
  {cost more off k n : Nat} {I : Word → Prop} {start m heap : Memory} {l l' : Fields}
  {rs area : List (Nat × Nat)} {msg next : List UInt8}

/-- Some known words are no longer needed. -/
theorem forget (h : Seat C p H a g I start area o l cost msg m) (sub : ∀ q ∈ l', q ∈ l) :
    Seat C p H a g I start area o l' cost msg m := ⟨h.locals.forget sub, h.buffer⟩

/-- A larger cost is also a bound. -/
theorem weaken (h : Seat C p H a g I start area o l cost msg m) (le : cost ≤ more) :
    Seat C p H a g I start area o l more msg m := ⟨h.locals.weaken le, h.buffer⟩

/-- Parts of the frame miss an object of the routine. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.parts {q : Word} (own : GoOwned p H a I q n m)
    (f : GoFrame p H a g I start m) (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top) :
    Clear (GoLocals.parts a rs) q n := by
  intro r mem
  obtain ⟨r, one, rfl⟩ := List.mem_map.mp mem
  exact own.frame f (inner r one)

/-- An effect on parts of the frame keeps the message. -/
theorem step (h : Seat C p H a g I start area o l cost msg m)
    (e : GoEffect p C H a.sp (GoLocals.parts a rs) more m heap) (avoid : Avoid l rs a.top)
    (fits : Within rs area) (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top) :
    Seat C p H a g I start area o l (cost + more) msg heap := by
  obtain ⟨ptr, cap, buffer⟩ := h.buffer
  exact ⟨h.locals.step (os := []) e (fun _ no => by cases no) avoid fits inner, ptr, cap,
    buffer.after e (buffer.head.parts h.locals.frame inner)
      (buffer.data.parts h.locals.frame inner)⟩

/-- One store to the frame. -/
theorem save (h : Seat C p H a g I start area o l cost msg m) (off k : Nat)
    (avoid : Avoid l [(off, k)] a.top) (fits : Within [(off, k)] area) (inner : off + k ≤ a.top)
    (value : readLE (storeLE k m (a.sp + word off) w) (a.sp + word off) k = x) :
    Seat C p H a g I start area o ((off, k, x) :: l) cost msg (storeLE k m (a.sp + word off) w) :=
  ⟨h.locals.save off k avoid fits inner value,
    (h.step (rs := [(off, k)]) (h.locals.stored off k w inner) avoid fits
      (by simpa using inner)).buffer⟩

/-- A call that appended to the buffer. -/
theorem sent {ptr cap : Word} (h : Seat C p H a g I start area o l cost msg m)
    (buffer : GoBuffer p H a I start o ptr cap msg m)
    (e : GoEffect p C H a.sp (GoBuffer.objects o ptr cap ++ GoLocals.parts a rs) more m heap)
    (reply : Appends p H o ptr cap next m heap) (avoid : Avoid l rs a.top) (fits : Within rs area)
    (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top) :
    Seat C p H a g I start area o l (cost + more) next heap :=
  ⟨h.locals.step e buffer.fresh avoid fits inner,
    buffer.grow h.locals.frame h.locals.effect.grown e reply⟩

/-- An effect on another new object keeps the message. -/
theorem object {q : Word} (h : Seat C p H a g I start area o l cost msg m)
    (own : GoLocals.Fresh p H a I start m [(q, n)])
    (apart : ∀ ptr cap, GoBuffer p H a I start o ptr cap msg m →
      Clear [(q, n)] o 40 ∧ Clear [(q, n)] ptr cap.toNat)
    (e : GoEffect p C H a.sp ([(q, n)] ++ GoLocals.parts a rs) more m heap)
    (avoid : Avoid l rs a.top) (fits : Within rs area) (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top) :
    Seat C p H a g I start area o l (cost + more) msg heap := by
  obtain ⟨ptr, cap, buffer⟩ := h.buffer
  have away := apart ptr cap buffer
  have both {b : Word} {k : Nat} (one : Clear [(q, n)] b k)
      (two : Clear (GoLocals.parts a rs) b k) : Clear ([(q, n)] ++ GoLocals.parts a rs) b k :=
    fun r mem => (List.mem_append.mp mem).elim (one r) (two r)
  exact ⟨h.locals.step e own avoid fits inner, ptr, cap,
    buffer.after e (both away.1 (buffer.head.parts h.locals.frame inner))
      (both away.2 (buffer.data.parts h.locals.frame inner))⟩

end Seat

/-- The memory determines the slice of a buffer. -/
theorem _root_.BtcLean.Impl.ISA.GoBuffer.same {p : Permissions} {H : GoHeap} {a : StackArea}
    {o ptr cap ptr' cap' : Word} {I : Word → Prop} {start m : Memory} {msg next : List UInt8}
    (h : GoBuffer p H a I start o ptr cap msg m) (h' : GoBuffer p H a I start o ptr' cap' next m) :
    ptr' = ptr ∧ cap' = cap :=
  ⟨h'.holds.base.symm.trans h.holds.base, h'.holds.room.symm.trans h.holds.room⟩

/-- A part of the frame above the area of a callee is a slice for it. -/
theorem _root_.BtcLean.Impl.ISA.Source.slot {p : Permissions} {H : GoHeap} {a : StackArea}
    {g : Word} {I : Word → Prop} {start m : Memory} {off n d top : Nat}
    (f : GoFrame p H a g I start m) (deep : d ≤ a.depth) (below : top ≤ off)
    (inner : off + n ≤ a.top) : Source p H ⟨a.sp, d, top⟩ m (a.sp + word off) n := by
  refine ⟨f.held.high f.held.read inner, f.slot inner, ⟨(f.held.high f.held.read inner).1, ?_⟩⟩
  intro i hi
  have low := f.held.deep
  have high := (f.held.base f.held.write).1
  change d + top ≤ (a.sp + word off + word i - (a.sp - word d)).toNat
  have base : (a.sp - word d).toNat = a.sp.toNat - d := StackArea.below_nat (by omega)
  have at_ : (a.sp + word off + word i).toNat = a.sp.toNat + off + i := by
    rw [BitVec.toNat_add, BitVec.toNat_add, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_sub, at_, base]
  omega

end BtcLean.Impl.ISA.Taproot
