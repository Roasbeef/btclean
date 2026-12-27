import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.GrowthLibrary
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # The library functions of `AddToBlockIndex` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open CoreSpend (Data heapLibrary)

/-- The library has these functions. -/
structure IndexCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop where
  /-- The hash. -/
  sha : lib.Covers (CoreSha.library p)
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- The growth policy of the header table. -/
  growth : lib.Covers (growthLibrary p)
  /-- The functions for red-black trees. -/
  trees : lib.Covers (treeLibrary p)
  /-- `memcmp`. -/
  compare : lib.Covers (compareLibrary p)

end BtcLean.Impl.ISA.RV64.Chain
