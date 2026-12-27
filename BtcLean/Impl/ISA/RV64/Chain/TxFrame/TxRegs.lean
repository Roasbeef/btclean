import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.SetErase
import BtcLean.Impl.ISA.RV64.Chain.ValueOut

/-!
  # The type `TxRegs`

  This type belongs to `TxFrame.lean`:
  the frame of CheckTransaction in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers that the function keeps after its first instructions. -/
structure TxRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 272#64
  /-- The state. -/
  u18 : u 18 = r 11
  /-- The address of the guard. -/
  u19 : u 19 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
