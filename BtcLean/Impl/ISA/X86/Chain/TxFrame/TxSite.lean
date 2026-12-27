import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.X86.Chain.Constant
import BtcLean.Impl.ISA.X86.Chain.Reject

/-!
  # The type `TxSite`

  This type belongs to `TxFrame.lean`:
  the frame of CheckTransaction in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TxAt FreshState)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the caller of the check provides. RDI is the transaction and RSI the state. -/
structure TxSite (p : Permissions) (H : Heap (UserData p)) (tx : Tx) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4824#64, 4824)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 4 - 4824#64) 4832
  /-- The transaction. -/
  object : TxAt (user p) (r 7) tx m
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 6) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 4824#64, 4832) (r 6, 72)
  /-- The texts of the rejections. -/
  texts : Constant p coreAMD64TransactionTextsBase coreAMD64TransactionTexts m
  /-- The start of the text for equal inputs. -/
  repeated : Constant p coreAMD64RepeatedTextBase coreAMD64RepeatedText m
  /-- The transaction is much smaller than the address space. -/
  small : tx.strippedSize < 2 ^ 62

end BtcLean.Impl.ISA.X86.Chain
