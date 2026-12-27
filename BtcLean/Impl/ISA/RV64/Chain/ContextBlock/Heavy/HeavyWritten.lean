import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Closing
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.FaultKnown
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `HeavyWritten`

  This type belongs to `ContextBlock/Heavy.lean`:
  the rejection of a block over the weight limit in ContextualCheckBlock of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The reason and the message are on the stack, and the stream does not exist any more. -/
structure HeavyWritten (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The reason. -/
  u8 : u 8 = r 2 - 664#64
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The message. -/
  u18 : u 18 = r 2 - 696#64
  /-- The address of the guard. -/
  u21 : u 21 = cell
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
  /-- The strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - 664#64 ∧ y.at_ = r 2 - 696#64 ∧
    x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344 ∧ Texts p H (lower r) 9 [y, x] m heap

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
