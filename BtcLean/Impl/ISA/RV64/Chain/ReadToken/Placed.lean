import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Done
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Regs
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Saved

/-!
  # A new block in Core's script reader

  The reader asks for a new block if the data do not fit the old one. The
  vector still leads to the old block while the data go into the new one.

  Checked claims:
  * `ReadPlaced.away`: the new block is apart from every range that was in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u q : Nat → Word}
  {b cell d a : Word} {c n k : Nat} {m heap : Memory}

/-- The new block at `d` has room for `n` bytes. The memory was `m` at the
start. -/
structure ReadPlaced (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (b : Word) (c n : Nat) (m : Memory) (u : Nat → Word) (d : Word)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : ReadRegs cell r q
  /-- The frame. -/
  saved : ReadSaved p lib cell r heap
  /-- The opcode. -/
  q19 : q 19 = u 19
  /-- The number of bytes. -/
  q20 : q 20 = BitVec.ofNat 64 n
  /-- The same number. -/
  q21 : q 21 = BitVec.ofNat 64 n
  /-- The new block. -/
  q22 : q 22 = d
  /-- The old vector. -/
  vector : ByteVector p H (r 13) [] b c heap
  /-- The cursor. -/
  cursor : readLE heap (r 10) 8 = u 9
  /-- The changes so far. -/
  since : Since H [] [(r 10, 8), (r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] n m heap
  /-- The program may use the new block. -/
  own : Owned p.readable p.writable 1 (d, n)
  /-- It does not wrap around the address space. -/
  wrap : d.toNat + n < 2 ^ 64
  /-- It is a block. -/
  nonzero : d ≠ 0#64
  /-- The block is live. -/
  live : H.block heap d n
  /-- It was not in use at the start. -/
  fresh : Unused H m (d, n)

/-- The new block is apart from every range that was in use. -/
theorem ReadPlaced.away (h : ReadPlaced p lib H cell r b c n m u d q heap)
    (own : H.Owned m a k) : Apart (d, n) (a, k) := h.fresh.apart own

end BtcLean.Impl.ISA.RV64.Chain
