import BtcLean.Impl.ISA.RV64.Parse.Parsed

/-!
  # The stack frame of `ReadCompactSize` on RV64

  Checked claims:
  * `CompactFrame.copied`: the frame survives a copy.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {v : Word} {m heap : Memory} {r : Nat → Word}

/-- The registers that the function saved below its caller's stack, and the copy
`v` of the guard. -/
structure CompactFrame (r : Nat → Word) (v : Word) (heap : Memory) : Prop where
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The guard. -/
  sg : readLE heap (r 2 - 40#64) 8 = v

/-- The frame survives a copy. -/
theorem CompactFrame.copied (h : CompactFrame r v m)
    (same : Copy m heap (r 2 - 40#64) (r 2 - 40#64) 40) : CompactFrame r v heap := by
  obtain ⟨s1, s8, s9, s18, sg⟩ := h
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Parse
