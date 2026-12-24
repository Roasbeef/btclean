import BtcLean.Impl.ISA.GoFrame

/-!
  # An object that a Go routine may write

  The routine got the object from the allocator, or its caller passed it as
  the destination. The object meets neither the stack area nor any input.

  Checked claims:
  * A fresh allocation is such an object, and it misses every earlier one.
  * The object keeps its status across every effect, and its contents across
    effects that spare it.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An object of `n` bytes at `o` that the routine may write. -/
structure GoOwned (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (o : Word)
    (n : Nat) (m : Memory) : Prop where
  /-- It can be read. -/
  read : Span p.readable o n
  /-- It can be written. -/
  write : Span p.writable o n
  /-- A runtime call leaves it alone. -/
  safe : Span (H.Safe a.sp m) o n
  /-- It lies outside the stack area. -/
  off : Span a.Off o n
  /-- It holds no input. -/
  apart : ∀ x, I x → n ≤ (x - o).toNat

namespace GoOwned

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g o b len : Word}
  {I J : Word → Prop} {start m heap : Memory} {rs : List (Word × Nat)} {cost n l k d top : Nat}

/-- The object after some steps. -/
theorem after (h : GoOwned p H a I o n m) (e : H.Grown cost m heap) : GoOwned p H a I o n heap :=
  { h with safe := h.safe.mono fun _ s => s.grown e }

/-- The contents of a safe slice survive an effect that spares it. -/
theorem _root_.BtcLean.Impl.ISA.GoEffect.argument {sp : Word}
    (e : GoEffect p C H sp rs cost m heap) (safe : Span (H.Safe sp m) b len.toNat)
    (spare : Clear rs b len.toNat) :
    ShaReply.argument heap b len = ShaReply.argument m b len := by
  unfold ShaReply.argument
  congr 1
  funext i
  exact congrArg UInt8.ofBitVec (e.kept _ (safe.2 i i.isLt) fun r mem => spare r mem i i.isLt)

/-- A read of safe bytes survives an effect that spares them. -/
theorem _root_.BtcLean.Impl.ISA.GoEffect.read {sp : Word}
    (e : GoEffect p C H sp rs cost m heap) (safe : Span (H.Safe sp m) b n)
    (spare : Clear rs b n) : readLE heap b n = readLE m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := safe.1; omega, fun i hi => safe.2 i (by omega)⟩
      fun r mem i hi => spare r mem i (by omega)]
    exact congrArg (fun b' : BitVec 8 => readLE m b n ||| (b'.zeroExtend 64 <<< (8 * n)))
      (e.kept _ (safe.2 n (Nat.lt_succ_self n)) fun r mem => spare r mem n (Nat.lt_succ_self n))

/-- A fresh allocation. The second memory is the one after the call. -/
theorem fresh (f : GoFrame p H a g I start m) (read : Span p.readable o n)
    (write : Span p.writable o n) (free : ∀ i, i < n → ¬H.live m (o + word i))
    (live : ∀ i, i < n → H.live heap (o + word i)) : GoOwned p H a I o n heap where
  read := read
  write := write
  safe := ⟨read.1, fun i hi => GoHeap.fresh_safe f.used.whole (free i hi) (live i hi)⟩
  off := ⟨read.1, fun i hi => f.used.free_off f.held (free i hi)⟩
  apart x mem := by
    by_contra! inside
    have bad := free _ inside
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at bad
    exact bad (f.safe x mem).live

/-- A fresh allocation misses an earlier object. -/
theorem miss (h : GoOwned p H a I o n m) (free : ∀ i, i < l → ¬H.live m (b + word i)) :
    DisjointRead b l o n := GoHeap.free_apart free (h.safe.mono fun _ s => s.live)

/-- The object as seen by a callee. -/
theorem callee (h : GoOwned p H a I o n m) (f : GoFrame p H a g J start m)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) : GoOwned p H (a.callee k d top) I o n m where
  read := h.read
  write := h.write
  safe := h.safe.mono fun _ s => f.held.safe s (by omega)
  off := h.off.mono fun _ s => f.held.off_callee s deep fits
  apart := h.apart

/-- The object as seen by a callee at the same stack pointer. -/
theorem enter (h : GoOwned p H a I o n m) (f : GoFrame p H a g J start m) (deep : d ≤ a.depth)
    (fits : top ≤ a.top) : GoOwned p H ⟨a.sp, d, top⟩ I o n m := by
  have c := h.callee f (k := 0) (d := d) (top := top) (by omega) (by omega)
  rwa [show a.callee 0 d top = ⟨a.sp, d, top⟩ from
    congrArg (fun b => (⟨b, d, top⟩ : StackArea)) (BitVec.sub_zero _)] at c

/-- The object misses the frame. -/
theorem frame (h : GoOwned p H a I o n m) (f : GoFrame p H a g J start m) {off : Nat}
    (fits : off + l ≤ a.top) : DisjointRead (a.sp + word off) l o n := f.held.apart h.off fits

/-- A write to the object is an effect that costs nothing. -/
theorem own (h : GoOwned p H a I o n m) (mem : (o, n) ∈ rs) (writes : Changes [(o, n)] m heap) :
    GoEffect p C H a.sp rs 0 m heap := by
  refine .plain (fun x mine => writes x fun r one => ?_) fun x _ off => writes x fun r one => ?_
  · obtain rfl := List.mem_singleton.mp one
    dsimp only
    by_contra! inside
    have bad := (h.safe.2 _ inside).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine
  obtain rfl := List.mem_singleton.mp one
  exact off _ mem

end GoOwned

end BtcLean.Impl.ISA
