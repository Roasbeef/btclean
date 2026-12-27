import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
  # The type `MessageRegs`

  This type belongs to `TxFail.lean`:
  the rejection of a block with a bad transaction in CheckBlock of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers of this reject path. -/
structure MessageRegs (cell : Word) (r u : Nat → Word) : Prop extends Regs cell r u where
  /-- The reason. -/
  u18 : u 18 = r 2 - 320#64
  /-- The text of the hash. -/
  u21 : u 21 = r 2 - 288#64
  /-- The reason of the transaction. -/
  u25 : u 25 = r 2 - 184#64

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
