import BtcLean.Impl.ISA.RV64.Parse.Parsed

/-!
  # The stack frame of the readers on RV64

  The readers of scripts, inputs and outputs save the same registers at the same
  distance from the stack of their caller.

  Checked claims:
  * `ReaderFrame.copied`: the frame survives a copy.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {v : Word} {m heap : Memory} {r : Nat → Word}

/-- The registers that the function saved below its caller's stack, and the copy
`v` of the guard. -/
structure ReaderFrame (r : Nat → Word) (v : Word) (heap : Memory) : Prop where
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The caller's register 27. -/
  s27 : readLE heap (r 2 - 104#64) 8 = r 27
  /-- The guard. -/
  sg : readLE heap (r 2 - 120#64) 8 = v

/-- The frame survives a copy. -/
theorem ReaderFrame.copied (h : ReaderFrame r v m)
    (same : Copy m heap (r 2 - 120#64) (r 2 - 120#64) 120) : ReaderFrame r v heap := by
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := h
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Parse
