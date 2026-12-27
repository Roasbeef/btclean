import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The stack frame of the readers on x86-64

  The readers of scripts, inputs, outputs and transactions save the same
  registers at the same distance from the return address.

  Checked claims:
  * `ReaderFrame.copied`: the frame survives a copy.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {v w : Word} {m heap : Memory} {r : Nat → Word}

/-- The registers that the function saved below its return address `w`, and the
copy `v` of the guard. -/
structure ReaderFrame (r : Nat → Word) (v w : Word) (heap : Memory) : Prop where
  /-- The return address. -/
  s0 : readLE heap (r 4) 8 = w
  /-- The caller's R15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's R14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's R13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's R12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's RBP. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's RBX. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = v

/-- The frame survives a copy. -/
theorem ReaderFrame.copied (h : ReaderFrame r v w m)
    (same : Copy m heap (r 4 - 64#64) (r 4 - 64#64) 72) : ReaderFrame r v w heap := by
  obtain ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := h
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Parse
