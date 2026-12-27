import BtcLean.Impl.ISA.RV64.Chain.ClockLibrary
import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary
import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary

/-!
  # The functions outside the proof that the contextual checks of Core call

  The checks sort block times, ask the clock, and build strings if they reject
  a header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open CoreSpend (Data heapLibrary)
open Wide

/-- The contracts of the called functions. The clock may show the seconds that
satisfy `shows`. -/
structure Cover (p : Permissions) (lib : Library) (H : Heap (Data p)) (shows : Nat → Prop) :
    Prop where
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)
  /-- `memmove` and `__clzdi2`. -/
  moves : lib.Covers (moveLibrary p)
  /-- The clock. -/
  clock : lib.Covers (clockLibrary p shows)
  /-- The printed version. -/
  format : lib.Covers (formatLibrary H)

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
