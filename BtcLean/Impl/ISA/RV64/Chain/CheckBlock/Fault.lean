import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame

/-!
  # The type `Fault`

  This type belongs to `Reject.lean`:
  the rejections of CheckBlock in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The rejections. -/
inductive Fault where
  /-- The block has no transaction or is too large. -/
  | size
  /-- The first transaction is not a coinbase. -/
  | missing
  /-- A later transaction is a coinbase. -/
  | multiple
  /-- There are too many signature operations. -/
  | counts

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
