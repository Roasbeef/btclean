import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.InvalidRegs
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.InvalidSaved
import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # The type `InvalidStored`

  This type belongs to `StateInvalid.lean`:
  recording a rejection in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The place for the reason is chosen, and the text may be stored. -/
structure InvalidStored (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (n : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InvalidSaved p lib cell r heap
  /-- The registers. -/
  regs : InvalidRegs cell n r u
  /-- The place and the changes so far. -/
  place : ∃ d, u 18 = d ∧ Storing p H (r 10 + 8#64) (r 2 - 4272#64, 4272) n 1 d m heap

end BtcLean.Impl.ISA.RV64.Chain
