import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.FaultRegs
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Refusing

/-!
  # The type `FaultKnown`

  This type belongs to `Reject.lean`:
  the rejections of CheckBlock in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The state records the rejection and the strings of the function still exist. -/
structure FaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : FaultRegs cell r u
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - 224#64 ∧ y.at_ = r 2 - 192#64 ∧
    Recorded p H (desk r) (r 11) 1#64 4 [y, x] m heap

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
