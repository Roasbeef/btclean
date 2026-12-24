import BtcLean.Impl.ISA.X86.Direction

/-!
  # The return from a linked hash function

  The contract keeps the callee-saved registers of the SysV interface.
  The caller-saved registers are left open.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha

open BtcLean.Impl.Btcd.RiscV (readLE)

/-- The SysV return from a service. -/
structure Back (s t : State) : Prop where
  /-- Control resumes at the pushed link. -/
  pc : t.pc = readLE s.mem (s.regs 4) 8
  /-- The link is popped. -/
  top : t.regs 4 = s.regs 4 + 8
  /-- RBX, RBP and R12 to R15 keep their values. -/
  kept : ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = s.regs j
  /-- The thread base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false

end BtcLean.Impl.ISA.X86.CoreSha
