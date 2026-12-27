import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame

/-!
  # The type `FaultRegs`

  This type belongs to `Reject.lean`:
  the rejections of CheckBlock in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers of a rejection. -/
structure FaultRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The reason. -/
  u8 : u 8 = r 2 - 224#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- The message. -/
  u22 : u 22 = r 2 - 192#64
  /-- The result false. -/
  u24 : u 24 = 0#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
