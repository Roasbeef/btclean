import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary.Unlink

/-!
  # The library functions of Core's set of candidate tips on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open CoreSpend (Data heapLibrary)

/-- The library has these functions. -/
structure TipCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- The insertion into a red-black tree. -/
  trees : lib.Covers (treeLibrary p)
  /-- The removal from a red-black tree. -/
  unlink : lib.Covers (unlinkLibrary p)

end BtcLean.Impl.ISA.RV64.Chain
