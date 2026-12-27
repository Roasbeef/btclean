import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Refused

/-!
  # The registers in the loop that marks entries in `AcceptBlockHeader` of Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers and the local variables in the loop. The failed entry is `w`. -/
structure Marking (c w : Word) (r u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer and the frame pointer. -/
  rest : Rest r u
  /-- The failed entry. -/
  u1 : u 1 = w
  /-- The set of changed entries. -/
  u3 : u 3 = c + 2168#64
  /-- The place of the current entry. -/
  u12 : u 12 = r 4 - 176#64
  /-- The block hash. -/
  u14 : u 14 = r 4 - 168#64
  /-- The state. -/
  state : readLE heap (r 4 - 192#64) 8 = r 2
  /-- The previous block hash in the header. -/
  parent : readLE heap (r 4 - 232#64) 8 = r 6 + 4#64

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
