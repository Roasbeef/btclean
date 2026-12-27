import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.StringAssign.AssignRegs
import BtcLean.Impl.ISA.RV64.Chain.StringAssign.AssignSaved
import BtcLean.Impl.ISA.RV64.Chain.StringStore

/-!
  # The type `AssignStored`

  This type belongs to `StringAssign.lean`:
  assigning a string in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The place for the text is chosen, and the text may be stored. -/
structure AssignStored (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : AssignSaved p lib cell r heap
  /-- The registers. -/
  regs : AssignRegs cell n r u
  /-- The place and the changes so far. -/
  place : ∃ d, u 18 = d ∧ Storing p H (r 10) (r 2 - 4176#64, 4176) n 1 d m heap

end BtcLean.Impl.ISA.RV64.Chain
