import BtcLean.Impl.ISA.X86.CoreTapRootRequest

/-!
  # The return of x86-64 ComputeTaprootMerkleRoot

  The condition states the result, the restored registers and a bound on
  the changed memory.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open ShaReply (argument)

/-- The state after the return for the call in `s`. The 32 bytes at `dst`
are `root`. -/
structure Reply (sp : Word) (s : State) (dst : Word) (root : List UInt8) (u : State) : Prop where
  /-- Control is at the caller's link and the registers are restored. -/
  site : CallSite (s.regs 4 + 8) s.fsBase s.regs (readLE s.mem (s.regs 4) 8) u
  /-- RAX is the result pointer. -/
  result : u.regs 0 = dst
  /-- The result. -/
  stored : argument u.mem dst 32#64 = root
  /-- Only the result and the stack block change. -/
  mem : Changes [(dst, 32), (sp + block.1, block.2)] s.mem u.mem

end BtcLean.Impl.ISA.X86.CoreTapRoot
