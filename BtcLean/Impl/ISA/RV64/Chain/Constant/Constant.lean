import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # The type `Constant`

  This type belongs to `Constant.lean`:
  constants and record counts in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE Text.Mapped Text.text)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- Read-only bytes of the binary. -/
structure Constant (p : Permissions) (a : Word) (code : Array (BitVec 8)) (m : Memory) : Prop where
  /-- The range. -/
  given : Given p 8 (a, code.size)
  /-- The contents. -/
  bytes : Text.Mapped a code m

end BtcLean.Impl.ISA.RV64.Chain
