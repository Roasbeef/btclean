import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.RV64.Chain.CheckBlockHeader
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.CheckTransaction

/-!
  # The type `Regs`

  This type belongs to `Frame.lean`:
  the frame of CheckBlock in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers that the function keeps after its first instructions. -/
structure Regs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
