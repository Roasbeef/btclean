import BtcLean.Impl.ISA.RV64.WireAsks
import BtcLean.Impl.ISA.RV64.WireDesk
import BtcLean.Impl.ISA.RV64.WireGate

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

/-- The conditions of the prologue of a writer at `base` with a frame of `k`
bytes and `n` spill bytes. -/
structure Opening (p : Permissions) (H : GoHeap) (S : Spot) (k n : Nat) (base : Word)
    (code : Array (BitVec 8)) (msg : List UInt8) (s : State) : Prop
    extends Gate p H S k n base code msg s where
  /-- The facts for the new frame. -/
  pen : Pen p H (S.push k) (k + 8 + n) msg s.mem
  /-- The buffer does not meet the code. -/
  away : DisjointRead S.b 8 base code.size

variable {p : Permissions} {H : GoHeap} {S : Spot} {k n top : Nat} {base : Word}
  {code : Array (BitVec 8)} {msg : List UInt8} {s : State}

/-- The facts at the entry give the conditions of the prologue. -/
theorem Pen.opens (pen : Pen p H S top msg s.mem) (stack : s.regs 2 = S.sp)
    (thread : s.regs 27 = S.g) (ex : TextAccess p base code.size) (deep : k ≤ S.depth)
    (pos : 0 < S.depth) (even : k % 8 = 0) (fits : 8 + n ≤ top) :
    Opening p H S k n base code msg s where
  toGate := pen.toLine.opens stack thread ex deep pos even fits
  pen := pen.push deep even (by omega)
  away := codeAway pen.buf.write ex.2

/-- The arguments of a nested writer give the conditions of the prologue. -/
theorem Pen.opening (pen : Pen p H S top msg s.mem) (asks : Asks S base s)
    (ex : TextAccess p base code.size) (deep : k ≤ S.depth) (pos : 0 < S.depth)
    (even : k % 8 = 0) (fits : 8 + n ≤ top) : Opening p H S k n base code msg s :=
  pen.opens asks.stack asks.thread ex deep pos even fits

/-- A slot of the frame can be read. -/
theorem Pen.load {m : Memory} (pen : Pen p H S top msg m) (off : Nat) (fits : off + 8 ≤ top)
    (even : off % 8 = 0) : DataAccess p.readable (S.sp + word off) 8 :=
  pen.frame.load fits even

/-- The bytes of the buffer are a slice for the writer. -/
theorem Pen.source {l : Nat} {m : Memory} (h : Pen p H S top msg m) (le : l ≤ 8) :
    Source p H (S.area top) m S.b l ∧ Clear (S.port.parts m) S.b l := by
  have whole := Source.owned h.buf
  refine ⟨⟨⟨by have := whole.1.1; omega, fun i hi => whole.1.2 i (by omega)⟩,
    ⟨by have := whole.2.1.1; omega, fun i hi => whole.2.1.2 i (by omega)⟩,
    ⟨by have := whole.2.2.1; omega, fun i hi => whole.2.2.2 i (by omega)⟩⟩, fun r mem i hi => ?_⟩
  exact (h.gap r mem).flip i (by omega)

end BtcLean.Impl.ISA.RV64.Wire
