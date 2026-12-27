import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Regs

/-!
  # The registers of `AcceptBlockHeader` after the checks in Core on x86-64

  Checked claims:
  * `Regs.ready`: the function may skip the checks with the registers of the start.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Wide

/-- The registers `u` and the memory `heap` in front of the acceptance of a header. The
registers were `r` at the start. -/
structure Ready (c : Word) (r u : Nat → Word) (heap : Memory) : Prop where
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
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The state. -/
  state : readLE heap (r 4 - 192#64) 8 = r 2
  /-- The proof of work of the whole chain was checked. -/
  checked : readLE heap (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64

/-- The first block needs no checks. -/
theorem Regs.ready {c : Word} {r u : Nat → Word} {heap : Memory} (h : Regs c r u heap) :
    Ready c r u heap :=
  ⟨h.u4, h.u5, h.u3, h.u12, h.u13, h.u14, h.df, h.state, h.checked⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
