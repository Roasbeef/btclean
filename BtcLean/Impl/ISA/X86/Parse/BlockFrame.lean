import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The stack frame of Core's block reader on x86-64

  Checked claims:
  * `BlockFrame.copied`: the frame survives a copy.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {v w : Word} {m heap : Memory} {r : Nat → Word}

/-- The registers that the function saved below its return address `w`, and the
guard `v`. -/
structure BlockFrame (r : Nat → Word) (v w : Word) (heap : Memory) : Prop where
  /-- The return address. -/
  s0 : readLE heap (r 4) 8 = w
  /-- The caller's R12. -/
  s12 : readLE heap (r 4 - 8#64) 8 = r 12
  /-- The caller's RBP. -/
  s5 : readLE heap (r 4 - 16#64) 8 = r 5
  /-- The caller's RBX. -/
  s3 : readLE heap (r 4 - 24#64) 8 = r 3
  /-- The guard. -/
  sg : readLE heap (r 4 - 32#64) 8 = v

/-- The frame survives a copy. -/
theorem BlockFrame.copied (h : BlockFrame r v w m)
    (same : Copy m heap (r 4 - 32#64) (r 4 - 32#64) 40) : BlockFrame r v w heap := by
  obtain ⟨s0, s12, s5, s3, sg⟩ := h
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Parse
