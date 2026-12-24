import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.WireAsks
import BtcLean.Impl.ISA.RV64.WireDesk

/-!
  # The prologue conditions of a wire writer on RV64

  Every wire writer checks the stack bound, moves the stack pointer and saves
  its link and arguments. This module derives what the prologue block needs
  from the facts at the entry.

  Checked claims:
  * The facts at the entry give all conditions of the prologue for any frame
    size.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The conditions of the prologue of a routine at `base` with a frame of `k`
bytes and `n` spill bytes. -/
structure Opening (p : Permissions) (H : GoHeap) (S : Spot) (k n : Nat) (base : Word)
    (code : Array (BitVec 8)) (msg : List UInt8) (s : State) : Prop where
  /-- The facts for the new frame. -/
  pen : Pen p H (S.push k) (k + 8 + n) msg s.mem
  /-- The frame can be written. -/
  write : ∀ l ≤ k + 8 + n, Span p.writable (S.push k).sp l
  /-- The frame can be read. -/
  read : ∀ l ≤ k + 8 + n, Span p.readable (S.push k).sp l
  /-- The frame does not meet the code. -/
  safe : ∀ l ≤ k + 8 + n, DisjointRead (S.push k).sp l base code.size
  /-- The buffer does not meet the code. -/
  away : DisjointRead S.b 8 base code.size
  /-- The frame is aligned. -/
  aligned : (S.push k).sp.toNat % 8 = 0
  /-- The caller's stack pointer lies above the frame. -/
  top : s.regs 2 = (S.push k).sp + word k
  /-- The stack bound can be read. -/
  guard : DataAccess p.readable (s.regs 27 + 16) 8
  /-- The stack bound allows the frame. -/
  room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2).toNat

variable {p : Permissions} {H : GoHeap} {S : Spot} {k n top : Nat} {base : Word}
  {code : Array (BitVec 8)} {msg : List UInt8} {s : State}

/-- The facts at the entry give the conditions of the prologue. -/
theorem Pen.opens (pen : Pen p H S top msg s.mem) (stack : s.regs 2 = S.sp)
    (thread : s.regs 27 = S.g) (ex : TextAccess p base code.size) (deep : k ≤ S.depth)
    (pos : 0 < S.depth) (even : k % 8 = 0) (fits : 8 + n ≤ top) :
    Opening p H S k n base code msg s := by
  have low := pen.push (k := k) (n := k + 8 + n) deep even (by omega)
  have part {P : Word → Prop} (all : Span P ((S.push k).sp - word (S.push k).depth)
      ((S.push k).depth + (k + 8 + n))) (l : Nat) (le : l ≤ k + 8 + n) :
      Span P (S.push k).sp l := by
    have a := low.frame.held.high (off := 0) (n := l) all (by change 0 + l ≤ k + 8 + n; omega)
    rwa [show ((S.push k).area (k + 8 + n)).sp + word 0 = (S.push k).sp from
      BitVec.add_zero _] at a
  exact {
    pen := low
    write := part low.frame.held.write
    read := part low.frame.held.read
    safe := fun l le => codeAway (part low.frame.held.write l le) ex.2
    away := codeAway pen.buf.write ex.2
    aligned := low.frame.aligned
    top := stack.trans (S.pop k)
    guard := by rw [thread]; exact ⟨pen.frame.guard.1, pen.frame.guard.2.1⟩
    room := by rw [thread, stack]; exact pen.guard (by omega) }

/-- The arguments of a nested writer give the conditions of the prologue. -/
theorem Pen.opening (pen : Pen p H S top msg s.mem) (asks : Asks S base s)
    (ex : TextAccess p base code.size) (deep : k ≤ S.depth) (pos : 0 < S.depth)
    (even : k % 8 = 0) (fits : 8 + n ≤ top) : Opening p H S k n base code msg s :=
  pen.opens asks.stack asks.thread ex deep pos even fits

/-- A slot of the frame can be read. -/
theorem Pen.load {m : Memory} (pen : Pen p H S top msg m) (off : Nat) (fits : off + 8 ≤ top)
    (even : off % 8 = 0) : DataAccess p.readable (S.sp + word off) 8 :=
  pen.frame.load fits even

/-- The table of the writer can be read and names the Write method. -/
theorem Pen.method {m : Memory} (pen : Pen p H S top msg m) :
    DataAccess p.readable (S.tab + 24) 8 ∧
      readLE m (S.tab + 24) 8 = SpendImages.btcdRV64ShaWriteBase := by
  obtain ⟨⟨aligned, read, _⟩, method⟩ := pen.table
  refine ⟨⟨?_, read.field 24 8 (by decide)⟩, method⟩
  rw [BitVec.toNat_add]
  change (_ + 24) % 2 ^ 64 % 8 = 0
  omega

/-- The bytes of the buffer are a slice for the writer. -/
theorem Pen.source {l : Nat} {m : Memory} (h : Pen p H S top msg m) (le : l ≤ 8) :
    Source p H (S.area top) m S.b l ∧ DisjointRead S.d 120 S.b l := by
  have whole := Source.owned h.buf
  refine ⟨⟨⟨by have := whole.1.1; omega, fun i hi => whole.1.2 i (by omega)⟩,
    ⟨by have := whole.2.1.1; omega, fun i hi => whole.2.1.2 i (by omega)⟩,
    ⟨by have := whole.2.2.1; omega, fun i hi => whole.2.2.2 i (by omega)⟩⟩, fun i hi => ?_⟩
  exact h.gap.flip i (by omega)

end BtcLean.Impl.ISA.RV64.Wire
