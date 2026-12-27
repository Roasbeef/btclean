import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Regs
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Saved
import BtcLean.Impl.ISA.RV64.Chain.CheckBlockHeader
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.CheckTransaction

/-!
  # The type `Stage`

  This type belongs to `Frame.lean`:
  the frame of CheckBlock in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The ranges that change outside the check of the merkle root and the final store. -/
abbrev ranges (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - 16752#64, 16752)]

/-- What holds at every place of the function. The changes of the frame cost `c` requests. -/
structure Stage (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The registers. -/
  regs : Regs cell r u
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState p H (r 11) heap

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
