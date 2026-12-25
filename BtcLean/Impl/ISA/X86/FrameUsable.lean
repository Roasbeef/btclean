import BtcLean.Impl.ISA.X86.FrameShape

/-!
  # Frames with room for storage calls on x86-64

  Some routines request or release storage.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A shape is large enough for storage calls and lies in user space. -/
structure FrameShape.Usable (A : FrameShape) : Prop where
  /-- There is room for storage calls and their return link. -/
  low : A.Fits [(18446744073709547512#64, 4104)]
  /-- The frame is not too large. -/
  small : A.depth + A.size < 2 ^ 47

end BtcLean.Impl.ISA.X86
