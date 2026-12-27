import BtcLean.Impl.ISA.X86.CoreTapClose

/-!
  # The return of the functions that compute a cache entry on x86-64

  The functions store the digest at the address that the caller gives, and
  change nothing else apart from their stack.
-/

namespace BtcLean.Impl.ISA.X86.CacheEntry

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)

/-- The state after the return of the routine `R` for the call in `s`. The
32 bytes at `dst` are `digest`. -/
structure Reply (R : Routine) (sp : Word) (s : State) (dst : Word) (digest : List UInt8)
    (u : State) : Prop where
  /-- Control is at the caller's link and the registers are restored. -/
  site : CallSite (s.regs 4 + 8) s.fsBase s.regs (readLE s.mem (s.regs 4) 8) u
  /-- The entry. -/
  stored : argument u.mem dst 32#64 = digest
  /-- Only the entry and the stack block change. -/
  mem : Changes [(dst, 32), (sp + below.1, R.size)] s.mem u.mem

end BtcLean.Impl.ISA.X86.CacheEntry
