import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
  # The type `Quartet`

  This type belongs to `TxFail.lean`:
  the rejection of a block with a bad transaction in CheckBlock of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The four strings of the first half. -/
structure Quartet (r : Nat → Word) (x y z t : Text) : Prop where
  /-- The reason of the transaction. -/
  x1 : x.at_ = r 2 - 184#64
  /-- The message of the transaction. -/
  y1 : y.at_ = r 2 - 152#64
  /-- The reason. -/
  z1 : z.at_ = r 2 - 320#64
  /-- The text of the hash. -/
  t1 : t.at_ = r 2 - 288#64
  /-- They are short. -/
  small : x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344 ∧ z.size + 1 ≤ 57344 ∧ t.size + 1 ≤ 57344

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
