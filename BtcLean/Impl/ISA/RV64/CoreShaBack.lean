import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # The return to RV64 SignatureHash

  The contract keeps the callee-saved registers and the two platform
  registers. The caller-saved registers are left open.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha

open BtcLean.Impl.Btcd.RiscV (State)

/-- GP, TP and S0 to S11, which every service returns unchanged. -/
def saved : List Nat := [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The return from a service. -/
structure Back (s t : State) : Prop where
  /-- Control resumes at the return address. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  top : t.regs 2 = s.regs 2
  /-- The saved registers keep their values. -/
  kept : ∀ j ∈ saved, t.regs j = s.regs j

end BtcLean.Impl.ISA.RV64.CoreSha
