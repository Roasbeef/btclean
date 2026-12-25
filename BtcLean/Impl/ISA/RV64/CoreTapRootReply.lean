import BtcLean.Impl.ISA.RV64.CoreTapRootRequest

/-!
  # The reply of RV64 ComputeTaprootMerkleRoot

  The function returns the pointer to its result and restores the
  callee-saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word State)
open ShaReply (argument)

/-- The state after the return for the call in `s`. The 32 bytes at `dst`
are `root`. -/
structure Reply (sp : Word) (s : State) (dst : Word) (root : List UInt8) (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ CoreSha.saved, u.regs j = s.regs j
  /-- A0 is the result pointer. -/
  result : u.regs 10 = dst
  /-- The result. -/
  stored : argument u.mem dst 32#64 = root
  /-- Only the result and the stack block change. -/
  mem : Changes [(dst, 32), (sp + block.1, block.2)] s.mem u.mem

end BtcLean.Impl.ISA.RV64.CoreTapRoot
