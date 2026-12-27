import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.KeySet

/-!
  # The type `SetCover`

  This type belongs to `SetFrame.lean`:
  the frame of the insertion into a set in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The functions that the insertion calls. -/
structure SetCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- `memcmp`. -/
  moves : lib.Covers (moveLibrary p)
  /-- The tree functions. -/
  trees : lib.Covers (treeLibrary p)

end BtcLean.Impl.ISA.RV64.Chain
