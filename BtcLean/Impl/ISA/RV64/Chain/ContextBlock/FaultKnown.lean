import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Fault
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Regs
import BtcLean.Impl.ISA.RV64.Chain.Reject

/-!
  # A recorded rejection in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The ranges that the rejections may change. The saved registers are not among them. -/
abbrev lower (r : Nat → Word) : List (Word × Nat) := [(r 11, 72), (r 2 - 17488#64, 17368)]

/-- The state records the rejection and the strings of the function still exist. -/
structure FaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (f : Fault) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The reason. -/
  u8 : u 8 = r 2 - 632#64
  /-- The message. -/
  u24 : u 24 = r 2 - 504#64
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- The copy of the script for the height has no block. -/
  short : f = .height → u 22 ≤ 28#64
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - 632#64 ∧ y.at_ = r 2 - 504#64 ∧
    Recorded p H (lower r) (r 11) 1#64 4 [y, x] m heap

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
