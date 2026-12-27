import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
  # The type `DropRegs`

  This type belongs to `TxFail.lean`:
  the rejection of a block with a bad transaction in CheckBlock of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers after the call of `ValidationState::Invalid`. -/
structure DropRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- The result false. -/
  u10 : u 10 = 0#64
  /-- The message. -/
  u8 : u 8 = r 2 - 224#64
  /-- The reason. -/
  u18 : u 18 = r 2 - 320#64
  /-- The message of the transaction. -/
  u19 : u 19 = r 2 - 152#64
  /-- The text of the hash. -/
  u21 : u 21 = r 2 - 288#64
  /-- The copy of the message of the transaction. -/
  u22 : u 22 = r 2 - 256#64
  /-- The reason of the transaction. -/
  u25 : u 25 = r 2 - 184#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
