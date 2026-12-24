import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.X86.TaprootFlag

/-!
  # The method Bytes of a Go buffer on x86-64

  Bytes returns the unread part of the buffer. No byte was read before, so it
  returns the whole slice.

  Checked claims:
  * The method returns the slice and changes only the unused stack.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
    (h : StageIn top area p H sp g depth I start o (Calls btcdAMD64BufferBytesBase b sp g) l cost
      size msg s) (user : Canonical p)
    (code : Linked p I start (btcdAMD64BufferBytesBase, btcdAMD64BufferBytes)) (deep : 16 ≤ depth)
    (arg : s.regs 0 = o) :
    CheckedArrives p s fun t =>
      StageIn top area p H sp g depth I start o (Runs b sp g) l cost size msg t ∧
      ∃ ptr cap, GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg t.mem ∧ t.regs 0 = ptr ∧
        t.regs 3 = word msg.length ∧ t.regs 1 = cap := by
  have run := h.run.run
  refine from_pc run.pc ?_
  have frame := h.seat.locals.frame
  have linkAt : sp - 8 = sp - word 16 + word 8 := by simp only [word]; bv_decide
  have bp : sp - 8 - 8 = sp - word 16 + word 0 := by simp only [word]; bv_decide
  have low : Seat writerAssert p H ⟨sp - word 16, depth - 16, 16 + top⟩ g I start
      (lowered 16 area) o ((8, 8, b) :: Fields.lowered 16 l) cost msg s.mem :=
    learn (h.seat.deeper (k := 16) deep rfl) 8 8 (by omega) (linkAt ▸ h.run.link)
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have avoid : Avoid ((8, 8, b) :: Fields.lowered 16 l) [(0, 8)] (16 + top) := fun f mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨by dsimp only; omega, fun r mem => ?_⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨by dsimp only; omega, .inl (Nat.le_refl 8)⟩
    obtain ⟨f, one, rfl⟩ := List.mem_map.mp mem
    have := h.seat.locals.inside f one
    refine ⟨by dsimp only at this ⊢; omega, fun r mem => ?_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
  x86_block text
  simp only [run.stack, bp]
  refine keep user low code 0 8 avoid (fun r mem => ⟨(0, 16), .head _, by
      obtain rfl := List.mem_singleton.mp mem
      decide⟩) (fun _ => Scan.read_eight _ _ _) (fun m1 low text => ?_) (by omega)
  obtain ⟨ptr, cap, buffer⟩ := low.buffer
  have get (off : Nat) (fits : off + 8 ≤ 40) : UserSpan p.readable (o + word off) 8 :=
    user.read (buffer.head.read.field off 8 fits)
  have get0 := get 0 (by decide)
  rw [show o + word 0 = o from BitVec.add_zero _] at get0
  have back : readLE m1 (sp - word 16 + word 8) 8 = b := low.locals.holds _ (.tail _ (.head _))
  x86_block text
  simp only [zeroAdd, arg, buffer.holds.size, buffer.holds.unread]
  refine ⟨get 8 (by decide), get 24 (by decide), ?_⟩
  rw [ite_eq_right (by
    simpa using fun zero => BitVec.eq_of_toNat_eq (by simpa [word] using zero.symm))]
  x86_block text
  simp only [zeroAdd, addZero, arg, buffer.holds.base, buffer.holds.room]
  have seat := (low.forget (l' := Fields.lowered 16 l) fun _ mem => .tail _ (.tail _ mem)).higher
    (k := 16) (a := ⟨sp, depth, top⟩) frame deep
  have rbp := load (w := word 0) (k := 8) user low (by change 0 + 8 ≤ 16 + top; omega)
  rw [show sp - word 16 + word 0 = sp - word 16 from BitVec.add_zero _] at rbp
  exact ⟨get0, get 16 (by decide), rbp, load user low (by change 8 + 8 ≤ 16 + top; omega),
    by erw [back]; exact h.run.canonical,
    ⟨⟨back, BitVec.sub_add_cancel _ _, run.thread, run.low, run.high⟩, seat, h.short⟩, ptr, cap,
    buffer.higher (k := 16) (a := ⟨sp, depth, top⟩) frame deep, by simp, BitVec.sub_zero _,
    BitVec.sub_zero _⟩

end BtcLean.Impl.ISA.X86.Taproot
