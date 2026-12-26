import BtcLean.Impl.ISA.HeldBuffer

/-!
  # A routine that appends to a buffer in its own frame

  Between two calls the routine relies on its saved words and on the message in
  its buffer. The buffer is a part of the frame that the callees may write.

  Checked claims:
  * A store to another part of the frame keeps the message.
  * A call that appends to the buffer extends the message and keeps the known
    words of the frame.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame, with a buffer at the offset `bin` that holds `msg`. -/
structure FrameSeat (C : GoAssert) (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word)
    (I : Word → Prop) (start : Memory) (area : List (Nat × Nat)) (bin : Nat) (l : Fields)
    (cost : Nat) (msg : List UInt8) (m : Memory) : Prop where
  /-- The frame. -/
  locals : GoLocals C p H a g I start start area l cost m
  /-- The buffer. -/
  buffer : ∃ ptr cap, FrameBuffer p H a I start bin ptr cap msg m

namespace FrameSeat

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g w x ptr cap : Word}
  {cost more bin off k n : Nat} {I : Word → Prop} {start m heap : Memory} {l l' : Fields}
  {rs area : List (Nat × Nat)} {msg next : List UInt8}

/-- Some known words are no longer needed. -/
theorem forget (h : FrameSeat C p H a g I start area bin l cost msg m) (sub : ∀ q ∈ l', q ∈ l) :
    FrameSeat C p H a g I start area bin l' cost msg m := ⟨h.locals.forget sub, h.buffer⟩

/-- Parts of the frame that do not overlap. -/
theorem parts (f : GoFrame p H a g I start m) (fits : bin + n ≤ a.top)
    (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top ∧ (r.1 + r.2 ≤ bin ∨ bin + n ≤ r.1)) :
    Clear (GoLocals.parts a rs) (a.sp + word bin) n := by
  intro r mem
  obtain ⟨r, one, rfl⟩ := List.mem_map.mp mem
  exact f.clear (inner r one).2 fits (inner r one).1

/-- An effect on other parts of the frame keeps the message. -/
theorem step (h : FrameSeat C p H a g I start area bin l cost msg m)
    (e : GoEffect p C H a.sp (GoLocals.parts a rs) more m heap) (avoid : Avoid l rs a.top)
    (fits : Within rs area) (high : bin + 40 ≤ a.top)
    (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top ∧ (r.1 + r.2 ≤ bin ∨ bin + 40 ≤ r.1)) :
    FrameSeat C p H a g I start area bin l (cost + more) msg heap := by
  obtain ⟨ptr, cap, buffer⟩ := h.buffer
  have top (r : Nat × Nat) (mem : r ∈ rs) := (inner r mem).1
  exact ⟨h.locals.step (os := []) e (fun _ no => by cases no) avoid fits top, ptr, cap,
    buffer.after h.locals.frame high e (parts h.locals.frame high inner)
      (buffer.data.parts h.locals.frame top)⟩

/-- One store to another part of the frame. -/
theorem save (h : FrameSeat C p H a g I start area bin l cost msg m) (off k : Nat)
    (avoid : Avoid l [(off, k)] a.top) (fits : Within [(off, k)] area) (high : bin + 40 ≤ a.top)
    (inner : off + k ≤ a.top ∧ (off + k ≤ bin ∨ bin + 40 ≤ off))
    (value : readLE (storeLE k m (a.sp + word off) w) (a.sp + word off) k = x) :
    FrameSeat C p H a g I start area bin ((off, k, x) :: l) cost msg
      (storeLE k m (a.sp + word off) w) :=
  ⟨h.locals.save off k avoid fits inner.1 value,
    (h.step (rs := [(off, k)]) (h.locals.stored off k w inner.1) avoid fits high
      (by simpa using inner)).buffer⟩

/-- A call that appended to the buffer. -/
theorem sent (h : FrameSeat C p H a g I start area bin l cost msg m)
    (buffer : FrameBuffer p H a I start bin ptr cap msg m)
    (e : GoEffect p C H a.sp (GoBuffer.objects (a.sp + word bin) ptr cap ++ GoLocals.parts a rs)
      more m heap)
    (reply : Appends p H (a.sp + word bin) ptr cap next m heap)
    (avoid : Avoid l ((bin, 40) :: rs) a.top) (fits : Within ((bin, 40) :: rs) area)
    (inner : ∀ r ∈ (bin, 40) :: rs, r.1 + r.2 ≤ a.top) :
    FrameSeat C p H a g I start area bin l (cost + more) next heap := by
  refine ⟨h.locals.step (os := [(ptr, cap.toNat)]) (rs := (bin, 40) :: rs) (e.mono fun r mem =>
    ⟨r, ?_, .refl _⟩) buffer.1 avoid fits inner,
    buffer.grow h.locals.frame h.locals.effect.grown e reply⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.map_cons] at mem ⊢
  tauto

end FrameSeat

end BtcLean.Impl.ISA
