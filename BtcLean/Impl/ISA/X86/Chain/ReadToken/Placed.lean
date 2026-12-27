import BtcLean.Impl.ISA.X86.Chain.ReadToken.Done
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Frame
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Regs

/-!
  # A new block in Core's script reader on x86-64

  The reader asks for a new block if the data do not fit the old one. The
  vector still leads to the old block while the data go into the new one.

  Checked claims:
  * `ReadPlaced.away`: the new block is apart from every range that was in use.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector Since Unused)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {fs : Word} {r u q : Nat → Word}
  {b src d a : Word} {c n k : Nat} {m heap : Memory}

/-- The new block at `d` has room for `n` bytes. The memory was `m` at the
start. -/
structure ReadPlaced (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (b : Word) (c n : Nat) (m : Memory) (src : Word) (u : Nat → Word) (d : Word) (q : Nat → Word)
    (heap : Memory) : Prop where
  /-- The registers. -/
  regs : ReadRegs r q
  /-- The frame. -/
  frame : ReadFrame p fs r m heap
  /-- The new block. -/
  q0 : q 0 = d
  /-- The number of bytes. -/
  q8 : q 8 = BitVec.ofNat 64 n
  /-- The data in the script. -/
  q13 : q 13 = src
  /-- The opcode. -/
  q14 : q 14 = u 14
  /-- The number of bytes. -/
  q15 : q 15 = BitVec.ofNat 64 n
  /-- The old vector. -/
  vector : ByteVector (user p) H (r 1) [] b c heap
  /-- The cursor. -/
  cursor : readLE heap (r 7) 8 = src
  /-- The changes so far. -/
  since : Since H [] [(r 7, 8), (r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] n m heap
  /-- The program may use the new block. -/
  own : Owned (reads p) (writes p) 1 (d, n)
  /-- It does not wrap around the address space. -/
  wrap : d.toNat + n < 2 ^ 64
  /-- It is a block. -/
  nonzero : d ≠ 0#64
  /-- The block is live. -/
  live : H.block heap d n
  /-- It was not in use at the start. -/
  fresh : Unused H m (d, n)

/-- The new block is apart from every range that was in use. -/
theorem ReadPlaced.away (h : ReadPlaced p H fs r b c n m src u d q heap)
    (own : H.Owned m a k) : Apart (d, n) (a, k) := h.fresh.apart own

end BtcLean.Impl.ISA.X86.Chain
