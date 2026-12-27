import BtcLean.Impl.ISA.RV64.CoreTapDigest

/-!
  # The return of the functions that compute a cache entry on RV64

  The functions store the digest at the address that the caller gives, and
  change nothing else apart from their stack.
-/

namespace BtcLean.Impl.ISA.RV64.CacheEntry

open BtcLean.Impl.Btcd.RiscV (Word State)
open Eval.WitnessHash (below)
open Hasher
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
  /-- The entry. -/
  stored : argument u.mem dst 32#64 = digest
  /-- Only the entry and the stack block change. -/
  mem : Changes [(dst, 32), (sp + below.1, R.size)] s.mem u.mem

end BtcLean.Impl.ISA.RV64.CacheEntry
