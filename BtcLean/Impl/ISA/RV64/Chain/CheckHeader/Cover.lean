import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.TextLength
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # The functions outside the proof that the header checks of Core call on RV64

  The checks hash the header, and a rejection builds strings on the heap.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open CoreSpend (Data heapLibrary)
open Wide

/-- The contracts of the called functions. -/
structure HeaderCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)
  /-- The SHA-256 hasher. -/
  hasher : lib.Covers (CoreSha.library p)

end BtcLean.Impl.ISA.RV64.Chain
