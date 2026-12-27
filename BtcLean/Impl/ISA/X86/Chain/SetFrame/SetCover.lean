import BtcLean.Impl.ISA.X86.Chain.CompareBytes
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary

/-!
  # The library functions for a set of outpoints in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The functions that the insertion calls. -/
structure SetCover (p : Permissions) (lib : Library) (H : Heap (UserData p)) : Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- `memcmp`. -/
  orders : lib.Covers (compareLibrary p)
  /-- The tree functions. -/
  trees : lib.Covers (treeLibrary p)

end BtcLean.Impl.ISA.X86.Chain
