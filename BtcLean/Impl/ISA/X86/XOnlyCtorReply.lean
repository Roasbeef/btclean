import BtcLean.Impl.ISA.X86.XOnlyCall

/-!
  # The return of the x86-64 XOnlyPubKey constructor

  The object holds the bytes of the span.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open ShaReply (argument)

/-- The state after the return, for the call in `s`. -/
structure CtorReply (sp : Word) (s : State) (obj src : Word) (u : State) : Prop where
  /-- Control is at the caller's link and the registers are restored. -/
  site : CallSite (s.regs 4 + 8) s.fsBase s.regs (readLE s.mem (s.regs 4) 8) u
  /-- The object holds the source. -/
  copied : argument u.mem obj 32#64 = argument s.mem src 32#64
  /-- Only the stack block and the object change. -/
  mem : Changes [(sp + low.1, low.2 + 24), (obj, 32)] s.mem u.mem

end BtcLean.Impl.ISA.X86.XOnly
