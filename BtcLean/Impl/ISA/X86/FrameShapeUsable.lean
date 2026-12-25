import BtcLean.Impl.ISA.X86.FrameShape

/-!
  # The record `FrameShape.Usable`

  A shape is large enough for storage calls and lies in user space.

  Checked claims: none. The module only states the type for `FrameState`.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- A shape is large enough for storage calls and lies in user space. -/
structure FrameShape.Usable (A : FrameShape) : Prop where
  /-- There is room for storage calls and their return link. -/
  low : A.Fits [(18446744073709547512#64, 4104)]
  /-- The frame is not too large. -/
  small : A.depth + A.size < 2 ^ 47

end BtcLean.Impl.ISA.X86
