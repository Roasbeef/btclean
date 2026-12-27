import BtcLean.Impl.ISA.X86.Chain.SigOps

/-!
  # What the caller of the legacy signature-operation count provides on x86-64

  Checked claims:
  * This module states the return address and the stack that the function needs.
-/

namespace BtcLean.Impl.ISA.X86.Chain.LegacySigOps

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller provides. -/
structure Called (p : Permissions) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The stack that the function and its calls use. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 232#64, 232)
  /-- The word with the return address. -/
  top : Shown (reads p) 8 (r 4, 8)

end BtcLean.Impl.ISA.X86.Chain.LegacySigOps
