import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.SetErase
import BtcLean.Impl.ISA.RV64.Chain.TxFrame.TxRegs
import BtcLean.Impl.ISA.RV64.Chain.TxFrame.TxSaved
import BtcLean.Impl.ISA.RV64.Chain.ValueOut

/-!
  # The type `TxStage`

  This type belongs to `TxFrame.lean`:
  the frame of CheckTransaction in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What holds at every place of the function. The changes of the frame cost `c` requests. -/
structure TxStage (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : TxSaved p lib cell r heap
  /-- The registers. -/
  regs : TxRegs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the stack and new blocks have changed. -/
  step : Since H [] [(r 2 - 4816#64, 4816)] c m heap

end BtcLean.Impl.ISA.RV64.Chain
