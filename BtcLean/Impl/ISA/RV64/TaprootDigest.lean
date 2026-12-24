import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.RV64.ShaResetRun
import BtcLean.Impl.ISA.RV64.TaprootStage

/-!
  # The nested digest of the btcd BIP341 signature hash on RV64

  For SINGLE the function hashes one output with a second SHA-256 digest while
  the buffer holds the message so far.

  Checked claims:
  * The new digest starts with the empty message.
  * A call that writes the digest and the frame keeps the buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state of the function while the digest at `d` holds `input`. -/
structure Nested (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o ptr cap d pc : Word) (l : Fields) (cost : Nat) (msg input : List UInt8)
    (s : State) : Prop where
  /-- The control state and the frame. -/
  ready : Ready p H sp g depth I start start pc l cost s
  /-- The buffer. -/
  buffer : GoBuffer p H ⟨sp, depth, 280⟩ I start o ptr cap msg s.mem
  /-- The digest. -/
  sink : GoSink p H ⟨sp, depth, 280⟩ I d input s.mem
  /-- The digest was free at the start. -/
  free : ∀ i, i < 120 → ¬H.live start (d + word i)
  /-- The digest misses the buffer. -/
  one : DisjointRead d 120 o 40
  /-- The digest misses the slice. -/
  two : DisjointRead d 120 ptr cap.toNat

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o ptr cap d a b : Word}
  {depth e fee cost more n size : Nat} {I : Word → Prop} {start : Memory} {l l' : Fields}
  {msg input next : List UInt8} {s t : State} {rs : List (Nat × Nat)}
  {post : State → Prop}

namespace Nested

/-- An effect on the digest and on parts of the frame. -/
theorem step (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s)
    (e : GoEffect p writerAssert H sp
      ([(d, 120)] ++ GoLocals.parts ⟨sp, depth, 280⟩ rs) more s.mem t.mem)
    (stream : ShaStream.At t.mem d next) (avoid : Avoid l rs 280) (fits : Within rs area)
    (inner : ∀ r ∈ rs, r.1 + r.2 ≤ 280) (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) :
    Nested p H sp g depth I start o ptr cap d b l (cost + more) msg next t := by
  have frame := h.ready.locals.frame
  have both {b : Word} {k : Nat} (one : DisjointRead d 120 b k)
      (two : Clear (GoLocals.parts ⟨sp, depth, 280⟩ rs) b k) :
      Clear ([(d, 120)] ++ GoLocals.parts ⟨sp, depth, 280⟩ rs) b k := fun r mem =>
    (List.mem_append.mp mem).elim (Clear.single one r) (two r)
  exact {
    ready := ⟨at_.1, at_.2.1, at_.2.2, h.ready.locals.step (os := [(d, 120)]) e (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨h.sink.toGoOwned, h.free⟩) avoid fits inner⟩
    buffer := h.buffer.after e (both h.one (h.buffer.head.parts frame inner))
      (both h.two (h.buffer.data.parts frame inner))
    sink := ⟨h.sink.toGoOwned.after e.grown, h.sink.aligned, stream⟩
    free := h.free
    one := h.one
    two := h.two }

/-- An effect on parts of the frame keeps the digest. -/
theorem slots (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s)
    (e : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, 280⟩ rs) more s.mem t.mem)
    (avoid : Avoid l rs 280) (fits : Within rs area) (inner : ∀ r ∈ rs, r.1 + r.2 ≤ 280)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) :
    Nested p H sp g depth I start o ptr cap d b l (cost + more) msg input t :=
  h.step (e.mono fun r mem => ⟨r, List.mem_append_right _ mem, .refl _⟩)
    (h.sink.after e (h.sink.toGoOwned.parts h.ready.locals.frame inner)).stream avoid fits inner at_

/-- One store to the frame. -/
theorem save (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s) (off k : Nat)
    (w x : Word) (mem : t.mem = storeLE k s.mem (sp + word off) w) (avoid : Avoid l [(off, k)] 280)
    (fits : Within [(off, k)] area) (inner : off + k ≤ 280)
    (value : readLE t.mem (sp + word off) k = x) (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) :
    Nested p H sp g depth I start o ptr cap d b ((off, k, x) :: l) cost msg input t := by
  have e := h.ready.locals.stored off k w inner
  have next := h.slots (rs := [(off, k)]) (t := t) (b := b) (by rw [mem]; exact e) avoid fits
    (by simpa using inner) at_
  refine { next with ready := ⟨at_.1, at_.2.1, at_.2.2, ?_⟩ }
  rw [mem] at value ⊢
  exact h.ready.locals.save off k avoid fits inner value

/-- The state needs only the memory and three registers. -/
theorem goto (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) (same : t.mem = s.mem) :
    Nested p H sp g depth I start o ptr cap d b l cost msg input t where
  ready := h.ready.goto at_ same
  buffer := by rw [same]; exact h.buffer
  sink := by rw [same]; exact h.sink
  free := h.free
  one := h.one
  two := h.two

/-- The stage of the function without the digest. -/
theorem stage (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s)
    (short : msg.length ≤ size) : Stage p H sp g depth I start o a l cost size msg s :=
  ⟨h.ready.pc, h.ready.stack, h.ready.thread, ⟨h.ready.locals, ptr, cap, h.buffer⟩, short⟩

/-- Some known words are no longer needed, and a larger cost is also a bound. -/
theorem relax (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s)
    (sub : ∀ q ∈ l', q ∈ l) (le : cost ≤ more) :
    Nested p H sp g depth I start o ptr cap d a l' more msg input s :=
  { h with
    ready := ⟨h.ready.pc, h.ready.stack, h.ready.thread, (h.ready.locals.forget sub).weaken le⟩ }

/-- A trampoline keeps the state and the argument registers. -/
theorem hop (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s)
    (jump : Hops p I start a b)
    (next : ∀ t, Nested p H sp g depth I start o ptr cap d b l cost msg input t →
      (∀ k, k ≠ 31 → t.regs k = s.regs k) → t.mem = s.mem → Served p lib post t) :
    Served p lib post s := by
  refine .block (from_pc h.ready.pc (jump s.mem s.regs h.ready.locals.frame.same))
    fun t ⟨pc, regs, mem⟩ => next t (h.goto ⟨pc, ?_, ?_⟩ mem) regs mem
  · exact (regs 2 (by decide)).trans h.ready.stack
  exact (regs 27 (by decide)).trans h.ready.thread

/-- The entry of a callee. -/
theorem enter {top : Nat} {code : Array (BitVec 8)}
    (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s)
    (linked : Linked p I start (a, code)) (deep : e ≤ depth) (fits : top ≤ 280)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) : GoEnter p H e top a code I start s where
  pc := h.ready.pc
  loaded := linked.now h.ready.locals.frame
  even := by rw [link]; exact even
  frame := by
    rw [h.ready.stack, h.ready.thread]
    exact h.ready.locals.frame.enter deep fits

/-- The room that is left. -/
theorem room (h : Nested p H sp g depth I start o ptr cap d a l cost msg input s)
    (all : cost + fee ≤ H.room start) : fee ≤ H.room s.mem := by
  have := h.ready.locals.effect.grown.room
  omega

end Nested

end BtcLean.Impl.ISA.RV64.Taproot
