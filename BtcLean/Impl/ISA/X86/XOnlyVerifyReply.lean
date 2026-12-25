import BtcLean.Impl.ISA.X86.XOnlyCall

/-!
  # The return of x86-64 XOnlyPubKey::VerifySchnorr

  The method returns its verdict in AL and changes only its stack.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word readLE)

/-- The state after the return, for the call in `s` and the verdict `ok`. -/
structure VerifyReply (sp : Word) (s : State) (ok : Bool) (u : State) : Prop where
  /-- Control is at the caller's link and the registers are restored. -/
  site : CallSite (s.regs 4 + 8) s.fsBase s.regs (readLE s.mem (s.regs 4) 8) u
  /-- AL is the verdict. -/
  result : (u.regs 0).truncate 8 = if ok then (1 : BitVec 8) else 0
  /-- Only the stack block changes. -/
  mem : Changes [(sp + low.1, low.2 + 104)] s.mem u.mem

end BtcLean.Impl.ISA.X86.XOnly
