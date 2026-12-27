import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # The registers of `AcceptBlockHeader` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers `u` while the function works with the header. The registers were `r` at the
start. -/
structure Regs (cell c : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 544#64
  /-- The `ChainstateManager`. -/
  u8 : u 8 = c
  /-- The state. -/
  u9 : u 9 = r 12
  /-- The block hash. -/
  u18 : u 18 = r 2 - 216#64
  /-- The place for the entry. -/
  u21 : u 21 = r 13
  /-- The proof of work of the whole chain was checked. -/
  u22 : u 22 = r 14
  /-- The header. -/
  u23 : u 23 = r 11
  /-- The address of the guard. -/
  u24 : u 24 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
