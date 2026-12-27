import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.SetErase
import BtcLean.Impl.ISA.RV64.Chain.ValueOut

/-!
  # The type `TxSite`

  This type belongs to `TxFrame.lean`:
  the frame of CheckTransaction in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What the caller of the check provides. A0 is the transaction and A1 the state. -/
structure TxSite (p : Permissions) (H : Heap (Data p)) (tx : Tx) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4816#64, 4816)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4816#64) 4816
  /-- The transaction. -/
  object : TxAt p (r 10) tx m
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 4816#64, 4816) (r 11, 72)
  /-- The texts of the rejections. -/
  texts : Constant p coreRV64TransactionTextsBase coreRV64TransactionTexts m
  /-- The inverses for the sizes of the records. -/
  inverses : Inverses p m
  /-- The maximum amount. -/
  money : MoneyLimit p m
  /-- The transaction is much smaller than the address space. -/
  small : tx.strippedSize < 2 ^ 62

end BtcLean.Impl.ISA.RV64.Chain
