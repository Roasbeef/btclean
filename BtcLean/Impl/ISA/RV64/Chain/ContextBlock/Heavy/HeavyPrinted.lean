import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Closing
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.FaultKnown
import BtcLean.Impl.ISA.RV64.Chain.StreamTexts.Messaging

/-!
  # The type `HeavyPrinted`

  This type belongs to `ContextBlock/Heavy.lean`:
  the rejection of a block over the weight limit in ContextualCheckBlock of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The reason is on the stack and the message is in the stream. -/
structure HeavyPrinted (p : Permissions) (lib : Library) (H : Heap (Data p)) (M : StreamModel p)
    (cell : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The reason. -/
  u8 : u 8 = r 2 - 664#64
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- The stream. -/
  u24 : u 24 = r 2 - 504#64
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState p H (r 11) heap
  /-- The string and the stream. -/
  record : ∃ x bs, x.at_ = r 2 - 664#64 ∧ x.size + 1 ≤ 57344 ∧
    Messaging p H M (lower r) 5 (r 2 - 504#64) bs [x] m heap

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
