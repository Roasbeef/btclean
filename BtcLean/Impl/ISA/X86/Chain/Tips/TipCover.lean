import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary.Unlink

/-!
  # The library functions of Core's set of candidate tips on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The library has these functions. -/
structure TipCover (p : Permissions) (lib : Library) (H : Heap (UserData p)) : Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- The insertion into a red-black tree. -/
  trees : lib.Covers (treeLibrary p)
  /-- The removal from a red-black tree. -/
  unlink : lib.Covers (unlinkLibrary p)

end BtcLean.Impl.ISA.X86.Chain
