import BtcLean.Impl.ISA.FrameSeat
import BtcLean.Impl.ISA.X86.TaprootStage
import BtcLean.Impl.ISA.X86.WriteRuns

/-!
  # A routine with a buffer in its frame between two calls on x86-64

  calcHashPrevOuts and calcHashSequence append to a buffer that is a part of
  their frame. The method Write of bytes.Buffer gets the address of this part.

  Checked claims:
  * A store to another part of the frame and a CALL keep the message.
  * After Write the message is longer by the bytes of the slice.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state of a routine with the control state `c`, which is a program
counter or a call. The routine may change the parts `area` of its frame, and
its buffer is at the offset `bin`. -/
structure FrameStage (top : Nat) (area : List (Nat × Nat)) (bin : Nat) (p : Permissions)
    (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop) (start : Memory)
    (c : State → Prop) (l : Fields) (cost size : Nat) (msg : List UInt8) (s : State) : Prop where
  /-- The control state. -/
  run : c s
  /-- The frame and the buffer. -/
  seat : FrameSeat writerAssert p H ⟨sp, depth, top⟩ g I start area bin l cost msg s.mem
  /-- A bound for the length of the message. -/
  short : msg.length ≤ size

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a b w x src : Word}
  {depth e fee cost size k n top bin most : Nat} {I : Word → Prop} {start m : Memory}
  {l l' : Fields} {msg input : List UInt8} {s t : State} {post : State → Prop}
  {area : List (Nat × Nat)} {c d : State → Prop}

/-- The function stores a word in its frame, outside the buffer, and continues
with its code. -/
theorem hold {pc fs : Word} {r : Nat → Word} {f : Flags} {code : Array (BitVec 8)} {base : Word}
    (user : Canonical p)
    (h : FrameSeat writerAssert p H ⟨sp, depth, top⟩ g I start area bin l cost msg m)
    (linked : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] top)
    (fits : Within [(off, k)] area)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, FrameSeat writerAssert p H ⟨sp, depth, top⟩ g I start area bin ((off, k, x) :: l)
      cost msg q → Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (high : bin + 40 ≤ top := by decide)
    (inner : off + k ≤ top ∧ (off + k ≤ bin ∨ bin + 40 ≤ off) := by decide) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off k avoid fits high inner (value m)
  exact ⟨user.write (h.locals.frame.held.high h.locals.frame.held.write inner.1), run _ next
    (linked.now next.locals.frame)⟩

namespace FrameStage

local notation "On" => FrameStage top area bin p H sp g depth I start

/-- The stage after a CALL. -/
theorem asks (h : FrameSeat writerAssert p H ⟨sp, depth, top⟩ g I start area bin l cost msg m)
    (deep : 8 ≤ depth) (short : msg.length ≤ size) (at_ : Enters a b sp g m t)
    (canonical : b.toNat < 2 ^ 47) (high : bin + 40 ≤ top := by decide) :
    On (Calls a b sp g) l cost size msg t := by
  refine ⟨.of at_ canonical, ?_, short⟩
  rw [at_.2]
  exact h.step (rs := []) (more := 0) (pushed h.locals.frame deep)
    (fun q mem => ⟨h.locals.inside q mem, fun _ no => by cases no⟩)
    (fun _ no => by cases no) high fun _ no => by cases no

/-- A word of the frame can be read. -/
theorem get (h : On c l cost size msg s) (user : Canonical p) {q : Word}
    (fits : q.toNat + k ≤ top) : UserSpan p.readable (sp + q) k :=
  view user h.seat.locals.frame fits

/-- A known word of the frame. -/
theorem know (h : On c l cost size msg s) (f : Nat × Nat × Word)
    (mem : f ∈ l) : readLE s.mem (sp + word f.1) f.2.1 = f.2.2 := h.seat.locals.holds f mem

/-- The room that is left. -/
theorem room (h : On c l cost size msg s)
    (all : cost + fee ≤ H.room start) : fee ≤ H.room s.mem := by
  have := h.seat.locals.effect.grown.room
  omega

/-- The function appends a slice. -/
theorem write (h : On (Calls btcdAMD64BufferWriteBase b sp g) l cost size msg s)
    (sums : WriteRuns p lib H e most fee I start)
    (code : Linked p I start (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite))
    (deep : 8 + e ≤ depth) (arg : s.regs 0 = sp + word bin) (at_ : s.regs 3 = src)
    (len : s.regs 1 = word input.length) (enough : input.length ≤ (s.regs 7).toNat)
    (source : Source p H ⟨s.regs 4, e, 40⟩ s.mem src input.length)
    (apart : ∀ ptr cap, FrameBuffer p H ⟨sp, depth, top⟩ I start bin ptr cap msg s.mem →
      Clear (GoBuffer.objects (sp + word bin) ptr cap) src input.length)
    (bytes : ShaReply.argument s.mem src (word input.length) = input)
    (avoid : Avoid l [(bin, 40), (0, 32)] top) (small : size + input.length ≤ most)
    (left : cost + fee ≤ H.room start)
    (next : ∀ t, On (Runs b sp g) l (cost + fee) (size + input.length) (msg ++ input) t →
      Served p lib post t)
    (within : Within [(bin, 40), (0, 32)] area := by decide)
    (high : bin + 40 ≤ top ∧ 32 ≤ bin ∧ bin % 8 = 0 := by decide) : Served p lib post s := by
  have frame := h.seat.locals.frame
  have short := h.short
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have held : HeldBuffer p H ⟨s.regs 4, e, 40⟩ I (s.regs 0) ptr cap msg s.mem := by
    rw [arg, h.run.run.stack]
    exact buffer.held (k := 8) frame deep (by omega) high.1 rfl high.2.2
  refine (sums.write I start ptr cap msg input s (fun _ h => h) (fun _ _ => rfl)
    (h.run.enter frame code deep (by omega)) held (by omega) (h.room left) len enough
    (by rw [at_]; exact source) (by rw [arg, at_]; exact apart ptr cap buffer)
    (by rw [at_, len]; exact bytes)).bind
    fun t ⟨ret, _, reply, effect⟩ => next t ⟨h.run.back ret, ?_, ?_⟩
  · rw [arg] at reply effect
    have effect := h.run.effect (qs := GoBuffer.objects (sp + word bin) ptr cap) frame (by omega)
      effect
    refine h.seat.sent (rs := [(0, 32)]) buffer effect reply avoid within fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact high.1
    change 0 + 32 ≤ top
    omega
  rw [List.length_append]
  omega

end FrameStage

end BtcLean.Impl.ISA.X86.Taproot
