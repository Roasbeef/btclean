import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.TaprootStage

/-!
  # The method Bytes of a Go buffer on RV64

  Bytes returns the unread part of the buffer. No byte was read before, so it
  returns the whole slice.

  Checked claims:
  * The trampoline and the method return the slice and change only the unused
    stack.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g o b : Word} {depth cost size top : Nat}
  {I : Word → Prop} {start : Memory} {l : Fields} {msg : List UInt8} {s : State}
  {area : List (Nat × Nat)}

/-- The caller gets the slice of its buffer. -/
theorem StageIn.bytes
    (h : StageIn top area p H sp g depth I start o btcdRV64BufferBytesTrampolineBase l cost size
      msg s)
    (jump : Linked p I start (btcdRV64BufferBytesTrampolineBase, btcdRV64BufferBytesTrampoline))
    (code : Linked p I start (btcdRV64BufferBytesBase, btcdRV64BufferBytes)) (deep : 8 ≤ depth)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (arg : s.regs 10 = o) :
    CheckedArrives p s fun t => StageIn top area p H sp g depth I start o b l cost size msg t ∧
      ∃ ptr cap, GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg t.mem ∧ t.regs 10 = ptr ∧
        t.regs 11 = word msg.length ∧ t.regs 12 = cap := by
  refine from_pc h.pc ?_
  have frame := h.seat.locals.frame
  have low : Seat writerAssert p H ⟨sp - word 8, depth - 8, 8 + top⟩ g I start (lowered 8 area) o
      (Fields.lowered 8 l) cost msg s.mem := h.seat.deeper (k := 8) deep rfl
  have hop := jump.now frame
  have hopEx := jump.1
  dsimp only at hop hopEx
  rv_window hop hopEx
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  rw [show btcdRV64BufferBytesTrampolineBase + (0#64 + (-1892352 + -1056)) &&& ~~~1 =
    btcdRV64BufferBytesBase by decide]
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound
  rv_window text ex
  simp only [h.stack, h.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  have at_ : sp + -8 = sp - word 8 := (BitVec.sub_eq_add_neg _ _).symm
  have zero : sp - word 8 + word 0 = sp - word 8 := BitVec.add_zero _
  have slot : Slot (8 + top) (word 0) 8 := ⟨by change 0 + 8 ≤ 8 + top; omega, rfl, rfl⟩
  have avoid : Avoid (Fields.lowered 8 l) [(0, 8)] (8 + top) := fun f mem => by
    obtain ⟨f, one, rfl⟩ := List.mem_map.mp mem
    have := h.seat.locals.inside f one
    refine ⟨by dsimp only at this ⊢; omega, fun r mem => ?_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
  -- The method saves its link twice.
  have linkAt {pc : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (low : Seat writerAssert p H ⟨sp - word 8, depth - 8, 8 + top⟩ g I start (lowered 8 area) o
        (Fields.lowered 8 l) cost msg m)
      (run : ∀ q, Seat writerAssert p H ⟨sp - word 8, depth - 8, 8 + top⟩ g I start
        (lowered 8 area) o ((0, 8, b) :: Fields.lowered 8 l) cost msg q →
        Text.Mapped btcdRV64BufferBytesBase btcdRV64BufferBytes q →
          CheckedArrives p ⟨pc, r, q⟩ post) :
      DataAccess p.writable (sp - word 8) 8 ∧
        CheckedArrives p ⟨pc, r, storeLE 8 m (sp - word 8) b⟩ post := by
    have done := keep (w := b) low code 0 8 avoid (fun r mem => ⟨(0, 8), .head _, by
      obtain rfl := List.mem_singleton.mp mem
      decide⟩) slot (fun _ => Scan.read_eight _ _ _) run (by omega)
    rwa [zero] at done
  rv_window text ex
  simp only [h.stack, at_, link]
  refine linkAt low fun m0 low text => ?_
  rv_window text ex
  simp only [h.stack, at_, link]
  refine linkAt (low.forget fun _ => .tail _) fun m1 low text => ?_
  obtain ⟨ptr, cap, buffer⟩ := low.buffer
  have get (off : Nat) (fits : off + 8 ≤ 40) (even : off % 8 = 0) :
      DataAccess p.readable (o + word off) 8 := by
    refine ⟨?_, buffer.head.read.field off 8 fits⟩
    have align := buffer.aligned
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have get0 := get 0 (by decide) rfl
  rw [show o + word 0 = o from BitVec.add_zero _] at get0
  have back : readLE m1 (sp - word 8) 8 = b := by
    have known := low.locals.holds _ (.head _)
    dsimp only at known
    rwa [zero] at known
  have room := load low slot
  rw [zero] at room
  rv_window text ex
  simp only [arg, buffer.holds.size, buffer.holds.unread]
  refine ⟨get 8 (by decide) rfl, get 24 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by simp)]
  rv_window text ex
  simp only [arg, buffer.holds.base, buffer.holds.room, back]
  have seat := (low.forget (l' := Fields.lowered 8 l) fun _ => .tail _).higher (k := 8)
    (a := ⟨sp, depth, top⟩) frame deep
  exact ⟨get 16 (by decide) rfl, get0, room, ⟨even, BitVec.sub_add_cancel _ _, h.thread, seat,
    h.short⟩, ptr, cap, buffer.higher (k := 8) (a := ⟨sp, depth, top⟩) frame deep, by simp,
    BitVec.sub_zero _, BitVec.sub_zero _⟩

end BtcLean.Impl.ISA.RV64.Taproot
