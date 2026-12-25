import BtcLean.Impl.ISA.RV64.CoreTapCheckRequest

/-!
  # The reply of RV64 XOnlyPubKey::CheckTapTweak

  The function returns a Boolean and restores the callee-saved registers. It
  changes only its stack block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapCheck

open BtcLean.Impl.Btcd.RiscV (Word State)

/-- The state after the return, for the call in `s` and the verdict `ok`. -/
structure Reply (sp : Word) (s : State) (ok : Bool) (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ CoreSha.saved, u.regs j = s.regs j
  /-- A0 is the verdict. -/
  result : u.regs 10 = if ok then 1 else 0
  /-- Only the stack block changes. -/
  mem : Changes [(sp + block.1, block.2)] s.mem u.mem

end BtcLean.Impl.ISA.RV64.CoreTapCheck
