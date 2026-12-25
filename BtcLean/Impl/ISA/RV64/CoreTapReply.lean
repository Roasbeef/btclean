import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.HasherEnv

/-!
  # The reply of Core's tagged hash functions on RV64

  All of these functions return the pointer to their result and restore the
  callee-saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTap

open BtcLean.Impl.Btcd.RiscV (Word State)
open Eval.WitnessHash (below)
open Hasher (Routine)
open ShaReply (argument)

/-- The state after the return of the routine `R` for the call in `s`. The
32 bytes at `dst` are `digest`. -/
structure Reply (R : Routine) (sp : Word) (s : State) (dst : Word) (digest : List UInt8)
    (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ CoreSha.saved, u.regs j = s.regs j
  /-- A0 is the result pointer. -/
  result : u.regs 10 = dst
  /-- The result. -/
  stored : argument u.mem dst 32#64 = digest
  /-- Only the result and the stack block change. -/
  mem : Changes [(dst, 32), (sp + below.1, R.size)] s.mem u.mem

end BtcLean.Impl.ISA.RV64.CoreTap
