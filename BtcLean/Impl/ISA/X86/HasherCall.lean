import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.HasherRoutine
import BtcLean.Impl.ISA.X86.WitnessHashPoint

/-!
  # A service call from an x86-64 hashing routine

  The state at a service entry is the caller's memory with the return
  link pushed. The receiver is in RDI.
-/

namespace BtcLean.Impl.ISA.X86.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open CoreSha (Service)
open Eval.WitnessHash (saved)

/-- The state at a service entry. The memory is `tmp` with the return
link pushed on top. -/
structure Call (R : Routine) (k : Service) (sp fs : Word) (g : Nat → Word) (tmp : Memory)
    (obj back : Word) (u : State) : Prop where
  /-- The linked entry of the service. -/
  pc : u.pc = k.base
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The only further write is the return link. -/
  mem : u.mem = storeLE 8 tmp (sp - 8) (R.base + back)
  /-- The stack pointer addresses the link. -/
  top : u.regs 4 = sp - 8
  /-- RDI is the receiver. -/
  obj : u.regs 7 = obj
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, u.regs j = g j

end BtcLean.Impl.ISA.X86.Hasher
