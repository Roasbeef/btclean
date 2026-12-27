import BtcLean.Impl.ISA.FrameSeat
import BtcLean.Impl.ISA.RV64.TaprootReady
import BtcLean.Impl.ISA.RV64.WriteRuns

/-!
  # A routine with a buffer in its frame between two calls on RV64

  calcHashPrevOuts and calcHashSequence append to a buffer that is a part of
  their frame. The method Write of bytes.Buffer gets the address of this part.

  Checked claims:
  * A store to another part of the frame keeps the message.
  * After Write the message is longer by the bytes of the slice.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state of a routine at one program counter. The routine may change the
parts `area` of its frame, and its buffer is at the offset `bin`. -/
structure FrameStage (top : Nat) (area : List (Nat × Nat)) (bin : Nat) (p : Permissions)
    (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop) (start : Memory) (pc : Word)
    (l : Fields) (cost size : Nat) (msg : List UInt8) (s : State) : Prop where
  /-- The program counter. -/
  pc : s.pc = pc
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The frame and the buffer. -/
  seat : FrameSeat writerAssert p H ⟨sp, depth, top⟩ g I start area bin l cost msg s.mem
  /-- A bound for the length of the message. -/
  short : msg.length ≤ size

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a b w x src : Word}
  {depth e fee cost size k top bin most : Nat} {I : Word → Prop} {start m : Memory}
  {l : Fields} {msg input : List UInt8} {s t : State} {post : State → Prop}
  {area : List (Nat × Nat)}

/-- The function stores a word in its frame, outside the buffer, and continues
with its code. -/
theorem hold {pc : Word} {r : Nat → Word} {code : Array (BitVec 8)} {base : Word}
    (h : FrameSeat writerAssert p H ⟨sp, depth, top⟩ g I start area bin l cost msg m)
    (linked : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] top)
    (fits : Within [(off, k)] area) (slot : Slot top (word off) k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, FrameSeat writerAssert p H ⟨sp, depth, top⟩ g I start area bin ((off, k, x) :: l)
      cost msg q → Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post)
    (high : bin + 40 ≤ top := by decide)
    (inner : off + k ≤ top ∧ (off + k ≤ bin ∨ bin + 40 ≤ off) := by decide) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off k avoid fits high inner (value m)
  exact ⟨h.locals.frame.grant slot, run _ next (linked.now next.locals.frame)⟩

namespace FrameStage

local notation "On" => FrameStage top area bin p H sp g depth I start

/-- An aligned word of the frame can be read. -/
theorem get (h : On a l cost size msg s) {q : Word} (slot : Slot top q k) :
    DataAccess p.readable (sp + q) k := h.seat.locals.frame.get slot

/-- A known word of the frame. -/
theorem know (h : On a l cost size msg s) (f : Nat × Nat × Word) (mem : f ∈ l) :
    readLE s.mem (sp + word f.1) f.2.1 = f.2.2 := h.seat.locals.holds f mem

/-- The room that is left. -/
theorem room (h : On a l cost size msg s) (all : cost + fee ≤ H.room start) :
    fee ≤ H.room s.mem := by
  have := h.seat.locals.effect.grown.room
  omega

/-- The function appends a slice through the trampoline of Write. -/
theorem write (h : On btcdRV64BufferWriteTrampolineBase l cost size msg s)
    (sums : WriteRuns p lib H e most fee I start)
    (jump : Hops p I start btcdRV64BufferWriteTrampolineBase btcdRV64BufferWriteBase)
    (code : Linked p I start (btcdRV64BufferWriteBase, btcdRV64BufferWrite)) (deep : e ≤ depth)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (arg : s.regs 10 = sp + word bin)
    (at_ : s.regs 11 = src) (len : s.regs 12 = word input.length)
    (enough : input.length ≤ (s.regs 13).toNat)
    (source : Source p H ⟨sp, e, 40⟩ s.mem src input.length)
    (apart : ∀ ptr cap, FrameBuffer p H ⟨sp, depth, top⟩ I start bin ptr cap msg s.mem →
      Clear (GoBuffer.objects (sp + word bin) ptr cap) src input.length)
    (bytes : ShaReply.argument s.mem src (word input.length) = input)
    (avoid : Avoid l [(bin, 40), (8, 32)] top) (small : size + input.length ≤ most)
    (left : cost + fee ≤ H.room start)
    (next : ∀ t, On b l (cost + fee) (size + input.length) (msg ++ input) t →
      Served p lib post t)
    (within : Within [(bin, 40), (8, 32)] area := by decide)
    (high : bin + 40 ≤ top ∧ 40 ≤ bin ∧ bin % 8 = 0 := by decide) : Served p lib post s := by
  refine .block (from_pc h.pc (jump s.mem s.regs h.seat.locals.frame.same))
    fun u ⟨upc, regs, um⟩ => ?_
  have frame := h.seat.locals.frame
  have short := h.short
  have u1 := (regs 1 (by decide)).trans link
  have u2 := (regs 2 (by decide)).trans h.stack
  have u27 := (regs 27 (by decide)).trans h.thread
  have u10 := (regs 10 (by decide)).trans arg
  have u11 := (regs 11 (by decide)).trans at_
  have u12 := (regs 12 (by decide)).trans len
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have same : (⟨sp, depth, top⟩ : StackArea).callee 0 e 40 = ⟨sp, e, 40⟩ := by
    simp [StackArea.callee, word]
  have held : HeldBuffer p H ⟨u.regs 2, e, 40⟩ I (u.regs 10) ptr cap msg u.mem := by
    have := buffer.held (k := 0) (d := e) (n := 40) frame (by simpa using deep) (by omega) high.1
      rfl high.2.2
    rw [same] at this
    rwa [u10, u2, um]
  refine (sums.write I start ptr cap msg input u (fun _ h => h) (fun _ _ => rfl)
    ⟨upc, by rw [um]; exact code.now frame, by rw [u1]; exact even,
      by rw [u2, u27, um]; exact frame.enter deep (by dsimp only; omega)⟩
    held (by omega) (by rw [um]; exact h.room left) u12
    (by rw [regs 13 (by decide)]; exact enough)
    (by rw [u11, u2, um]; exact source)
    (by rw [u10, u11]; exact apart ptr cap buffer)
    (by rw [u11, u12, um]; exact bytes)).bind
    fun t ⟨ret, _, reply, effect⟩ => next t ⟨ret.1.trans u1, ret.2.1.trans u2, ret.2.2.trans u27,
      ?_, ?_⟩
  · rw [u10, um] at reply
    rw [u10, u2, um] at effect
    refine h.seat.sent (rs := [(8, 32)]) buffer effect reply avoid within fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact high.1
    change 8 + 32 ≤ top
    omega
  rw [List.length_append]
  omega

end FrameStage

end BtcLean.Impl.ISA.RV64.Taproot
