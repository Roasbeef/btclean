import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.MessageRegs
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Transactions
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
  # The type `Printing`

  This type belongs to `TxFail.lean`:
  the rejection of a block with a bad transaction in CheckBlock of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The function builds its message. The strings `ts` exist and have cost `c` requests. -/
structure Printing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (ts : List Text) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The registers. -/
  regs : MessageRegs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState p H (r 11) heap
  /-- The strings. -/
  strings : Texts p H (ranges r) c ts m heap

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
