import BtcLean.Impl.ISA.X86.Chain.HeaderTable.GrowthLibrary
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary
import BtcLean.Impl.ISA.X86.CoreShaLibrary

/-!
  # The library functions of `AddToBlockIndex` in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The library has these functions. -/
structure IndexCover (p : Permissions) (lib : Library) (H : Heap (UserData p)) : Prop where
  /-- The hash. -/
  sha : lib.Covers (CoreSha.library p)
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- The growth policy of the header table. -/
  growth : lib.Covers (growthLibrary p)
  /-- The functions for red-black trees. -/
  trees : lib.Covers (treeLibrary p)

end BtcLean.Impl.ISA.X86.Chain
