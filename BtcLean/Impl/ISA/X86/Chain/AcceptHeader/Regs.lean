import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The registers and the local variables of `AcceptBlockHeader` in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Wide

/-- The registers `u` and the memory `heap` while the function works with the header. The
registers were `r` at the start. -/
structure Regs (c : Word) (r u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 232#64
  /-- The frame pointer. -/
  u5 : u 5 = r 4 - 8#64
  /-- The `ChainstateManager`. -/
  u3 : u 3 = c
  /-- The header. -/
  u12 : u 12 = r 6
  /-- The place for the entry. -/
  u13 : u 13 = r 1
  /-- The block hash. -/
  u14 : u 14 = r 4 - 168#64
  /-- The table of all headers. -/
  u15 : u 15 = c + 2528#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The state. -/
  state : readLE heap (r 4 - 192#64) 8 = r 2
  /-- The proof of work of the whole chain was checked. -/
  checked : readLE heap (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
