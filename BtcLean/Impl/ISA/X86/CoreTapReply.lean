import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.HasherRoutine

/-!
  # The return of Core's tagged hash functions on x86-64

  The condition states the result, the restored registers and a bound on
  the changed memory.
-/

namespace BtcLean.Impl.ISA.X86.CoreTap

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open Eval.WitnessHash (below)
open Hasher (Routine)
open ShaReply (argument)

/-- The state after the return of the routine `R` for the call in `s`. The
32 bytes at `dst` are `digest`. -/
structure Reply (R : Routine) (sp : Word) (s : State) (dst : Word) (digest : List UInt8)
    (u : State) : Prop where
  /-- Control is at the caller's link and the registers are restored. -/
  site : CallSite (s.regs 4 + 8) s.fsBase s.regs (readLE s.mem (s.regs 4) 8) u
  /-- RAX is the result pointer. -/
  result : u.regs 0 = dst
  /-- The result. -/
  stored : argument u.mem dst 32#64 = digest
  /-- Only the result and the stack block change. -/
  mem : Changes [(dst, 32), (sp + below.1, R.size)] s.mem u.mem

end BtcLean.Impl.ISA.X86.CoreTap
