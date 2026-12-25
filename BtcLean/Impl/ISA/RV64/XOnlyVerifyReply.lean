import BtcLean.Impl.ISA.RV64.XOnlyCall

/-!
  # The return of RV64 XOnlyPubKey::VerifySchnorr

  The method returns its verdict in A0 and changes only its stack.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word State)
open CoreSha (saved)

/-- The state after the return, for the call in `s` and the verdict `ok`. -/
structure VerifyReply (sp : Word) (s : State) (ok : Bool) (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ saved, u.regs j = s.regs j
  /-- A0 is the verdict. -/
  result : u.regs 10 = if ok then 1 else 0
  /-- Only the stack block changes. -/
  mem : Changes [(sp + low.1, low.2 + 144)] s.mem u.mem

end BtcLean.Impl.ISA.RV64.XOnly
