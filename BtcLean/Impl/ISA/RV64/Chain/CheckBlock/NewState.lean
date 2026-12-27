import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Size

/-!
  # The type `NewState`

  This type belongs to `Transactions.lean`:
  the loop over the transactions in CheckBlock of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The new state for a transaction. -/
structure NewState (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (heap : Memory) :
    Prop where
  /-- It has no verdict. -/
  fresh : FreshState p H (r 2 - 192#64) heap
  /-- The reason is empty. -/
  reason : StringAt p H (r 2 - 184#64) 0 [] heap
  /-- The message is empty. -/
  message : StringAt p H (r 2 - 152#64) 0 [] heap

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
