import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Frame

/-!
  # The type `RejectCover`

  This type belongs to `Reject.lean`:
  the rejections of CheckWitnessMalleation of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The functions that the rejections call. -/
structure RejectCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)
  /-- The formatter. -/
  makers : lib.Covers (makerLibrary H)

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
