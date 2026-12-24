import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.ShaResetRun
import BtcLean.Impl.ISA.X86.TaprootStage

/-!
  # The nested digest of the btcd BIP341 signature hash on x86-64

  For SINGLE the function hashes one output with a second SHA-256 digest while
  the buffer holds the message so far.

  Checked claims:
  * The new digest starts with the empty message.
  * A call that writes the digest and the frame keeps the buffer.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state of the function while the digest at `d` holds `input`. -/
structure Nested (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o ptr cap d : Word) (c : State → Prop) (l : Fields) (cost : Nat)
    (msg input : List UInt8) (s : State) : Prop where
  /-- The control state and the frame. -/
  ready : Ready p H sp g depth I start start c l cost s
  /-- The buffer. -/
  buffer : GoBuffer p H ⟨sp, depth, 272⟩ I start o ptr cap msg s.mem
  /-- The digest. -/
  sink : GoSink p H ⟨sp, depth, 272⟩ I d input s.mem
  /-- The digest was free at the start. -/
  free : ∀ i, i < 120 → ¬H.live start (d + word i)
  /-- The digest misses the buffer. -/
  one : DisjointRead d 120 o 40
  /-- The digest misses the slice. -/
  two : DisjointRead d 120 ptr cap.toNat

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o ptr cap d a b : Word}
  {c z : State → Prop}
  {depth e fee cost more n size : Nat} {I : Word → Prop} {start : Memory} {l l' : Fields}
  {msg input next : List UInt8} {s t : State} {rs : List (Nat × Nat)}
  {post : State → Prop}

namespace Nested

/-- An effect on the digest and on parts of the frame. -/
theorem step (h : Nested p H sp g depth I start o ptr cap d c l cost msg input s)
    (e : GoEffect p writerAssert H sp
      ([(d, 120)] ++ GoLocals.parts ⟨sp, depth, 272⟩ rs) more s.mem t.mem)
    (stream : ShaStream.At t.mem d next) (avoid : Avoid l rs 272) (fits : Within rs area)
    (inner : ∀ r ∈ rs, r.1 + r.2 ≤ 272) (at_ : z t) :
    Nested p H sp g depth I start o ptr cap d z l (cost + more) msg next t := by
  have frame := h.ready.locals.frame
  have both {b : Word} {k : Nat} (one : DisjointRead d 120 b k)
      (two : Clear (GoLocals.parts ⟨sp, depth, 272⟩ rs) b k) :
      Clear ([(d, 120)] ++ GoLocals.parts ⟨sp, depth, 272⟩ rs) b k := fun r mem =>
    (List.mem_append.mp mem).elim (Clear.single one r) (two r)
  exact {
    ready := ⟨at_, h.ready.locals.step (os := [(d, 120)]) e (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨h.sink.toGoOwned, h.free⟩) avoid fits inner⟩
    buffer := h.buffer.after e (both h.one (h.buffer.head.parts frame inner))
      (both h.two (h.buffer.data.parts frame inner))
    sink := ⟨h.sink.toGoOwned.after e.grown, h.sink.aligned, stream⟩
    free := h.free
    one := h.one
    two := h.two }

/-- An effect on parts of the frame keeps the digest. -/
theorem slots (h : Nested p H sp g depth I start o ptr cap d c l cost msg input s)
    (e : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, 272⟩ rs) more s.mem t.mem)
    (avoid : Avoid l rs 272) (fits : Within rs area) (inner : ∀ r ∈ rs, r.1 + r.2 ≤ 272)
    (at_ : z t) :
    Nested p H sp g depth I start o ptr cap d z l (cost + more) msg input t :=
  h.step (e.mono fun r mem => ⟨r, List.mem_append_right _ mem, .refl _⟩)
    (h.sink.after e (h.sink.toGoOwned.parts h.ready.locals.frame inner)).stream avoid fits inner at_

/-- One store to the frame. -/
theorem save (h : Nested p H sp g depth I start o ptr cap d c l cost msg input s) (off k : Nat)
    (w x : Word) (mem : t.mem = storeLE k s.mem (sp + word off) w) (avoid : Avoid l [(off, k)] 272)
    (fits : Within [(off, k)] area) (inner : off + k ≤ 272)
    (value : readLE t.mem (sp + word off) k = x) (at_ : z t) :
    Nested p H sp g depth I start o ptr cap d z ((off, k, x) :: l) cost msg input t := by
  have e := h.ready.locals.stored off k w inner
  have next := h.slots (rs := [(off, k)]) (t := t) (by rw [mem]; exact e) avoid fits
    (by simpa using inner) at_
  refine { next with ready := ⟨at_, ?_⟩ }
  rw [mem] at value ⊢
  exact h.ready.locals.save off k avoid fits inner value

/-- The state needs only the memory and the control state. -/
theorem goto (h : Nested p H sp g depth I start o ptr cap d c l cost msg input s)
    (at_ : z t) (same : t.mem = s.mem) :
    Nested p H sp g depth I start o ptr cap d z l cost msg input t where
  ready := h.ready.goto at_ same
  buffer := by rw [same]; exact h.buffer
  sink := by rw [same]; exact h.sink
  free := h.free
  one := h.one
  two := h.two

/-- The stage of the function without the digest. -/
theorem stage (h : Nested p H sp g depth I start o ptr cap d c l cost msg input s)
    (short : msg.length ≤ size) : Stage p H sp g depth I start o c l cost size msg s :=
  ⟨h.ready.run, ⟨h.ready.locals, ptr, cap, h.buffer⟩, short⟩

/-- Some known words are no longer needed, and a larger cost is also a bound. -/
theorem relax (h : Nested p H sp g depth I start o ptr cap d c l cost msg input s)
    (sub : ∀ q ∈ l', q ∈ l) (le : cost ≤ more) :
    Nested p H sp g depth I start o ptr cap d c l' more msg input s :=
  { h with
    ready := ⟨h.ready.run, (h.ready.locals.forget sub).weaken le⟩ }

/-- The state after a CALL. -/
theorem asks (h : Nested p H sp g depth I start o ptr cap d c l cost msg input s)
    (deep : 8 ≤ depth) (at_ : Enters a b sp g s.mem t) (canonical : b.toNat < 2 ^ 47) :
    Nested p H sp g depth I start o ptr cap d (Calls a b sp g) l cost msg input t := by
  refine h.slots (rs := []) (more := 0) ?_ (fun q mem => ⟨h.ready.locals.inside q mem,
    fun _ no => by cases no⟩) (fun _ no => by cases no) (fun _ no => by cases no)
    (.of at_ canonical)
  rw [at_.2]
  exact pushed h.ready.locals.frame deep

/-- The room that is left. -/
theorem room (h : Nested p H sp g depth I start o ptr cap d c l cost msg input s)
    (all : cost + fee ≤ H.room start) : fee ≤ H.room s.mem := by
  have := h.ready.locals.effect.grown.room
  omega

end Nested

end BtcLean.Impl.ISA.X86.Taproot
