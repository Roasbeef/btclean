import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.XOnlyClears

/-!
  # The return of the RV64 XOnlyPubKey constructor

  The object holds the bytes of the span.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word State)
open CoreSha (saved)
open ShaReply (argument)
open StackBlock (spots)

/-- The state after the return, for the call in `s`. -/
structure CtorReply (sp : Word) (s : State) (o src : Word) (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ saved, u.regs j = s.regs j
  /-- The object holds the bytes of the span. -/
  stored : argument u.mem (sp + o) 32#64 = argument s.mem src 32#64
  /-- Only the object and the stack below the caller change. -/
  mem : Changes (spots sp (ctorWrites o)) s.mem u.mem

end BtcLean.Impl.ISA.RV64.XOnly
