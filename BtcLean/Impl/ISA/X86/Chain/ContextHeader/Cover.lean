import BtcLean.Impl.ISA.X86.Chain.ClockLibrary
import BtcLean.Impl.ISA.X86.Chain.FormatLibrary
import BtcLean.Impl.ISA.X86.Chain.TextLength

/-!
  # The functions outside the proof that the contextual checks of Core call

  The checks ask the clock, and they build strings if they reject a header.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The contracts of the called functions. The clock may show the seconds that
satisfy `shows`. -/
structure Cover (p : Permissions) (lib : Library) (H : Heap (UserData p)) (shows : Nat → Prop) :
    Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)
  /-- The clock. -/
  clock : lib.Covers (clockLibrary p shows)
  /-- The printed version. -/
  format : lib.Covers (formatLibrary H)

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
