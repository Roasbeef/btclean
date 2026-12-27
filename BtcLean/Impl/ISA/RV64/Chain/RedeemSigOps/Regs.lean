import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # The registers of Core's count for a spent output

  These registers have the same values in the whole loop over the script of the
  input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers in the loop. -/
structure RedeemRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The script of the input. -/
  u8 : u 8 = r 11
  /-- The vector. -/
  u9 : u 9 = r 2 - 144#64
  /-- The largest size inside the object. -/
  u18 : u 18 = 28#64
  /-- The cursor. -/
  u19 : u 19 = r 2 - 152#64
  /-- The place of the opcode. -/
  u20 : u 20 = r 2 - 156#64
  /-- The largest push opcode. -/
  u21 : u 21 = 96#64
  /-- The address of the guard. -/
  u22 : u 22 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
