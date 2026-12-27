import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
  # The registers in the loop that marks entries in `AcceptBlockHeader` of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers in the loop. The failed entry is `w`. -/
structure Marking (cell c w : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 544#64
  /-- The set of changed entries. -/
  u8 : u 8 = c + 2168#64
  /-- The state. -/
  u9 : u 9 = r 12
  /-- The block hash. -/
  u18 : u 18 = r 2 - 216#64
  /-- The place of the current entry. -/
  u19 : u 19 = r 2 - 528#64
  /-- The address of the guard. -/
  u24 : u 24 = cell
  /-- The previous block hash in the header. -/
  u25 : u 25 = r 11 + 4#64
  /-- The failed entry. -/
  u27 : u 27 = w
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
