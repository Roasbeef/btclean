import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # The registers of Core's script reader

  These registers have the same values from the prologue to the return.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers after the prologue. -/
structure ReadRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 112#64
  /-- The cursor. -/
  u8 : u 8 = r 10
  /-- The place of the opcode. -/
  u12 : u 12 = r 12
  /-- The vector. -/
  u13 : u 13 = r 13
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
