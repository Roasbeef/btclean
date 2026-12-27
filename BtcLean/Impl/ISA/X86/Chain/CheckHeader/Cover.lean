import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.TextLength

/-!
  # The functions outside the proof that the header checks of Core call on x86-64

  The checks hash the header, and a rejection builds strings on the heap.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The contracts of the called functions. -/
structure HeaderCover (p : Permissions) (lib : Library) (H : Heap (UserData p)) : Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)
  /-- The SHA-256 hasher. -/
  hasher : lib.Covers (CoreSha.library p)

end BtcLean.Impl.ISA.X86.Chain
