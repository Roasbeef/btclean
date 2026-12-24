import BtcLean.Impl.ISA.X86.WitnessHashPoint

/-!
  # A service call from x86-64 SignatureHash

  The state at a service entry is the caller's memory with the return
  link pushed. The receiver is in RDI.

  Checked claims:
  * The services' scratch area is the lowest part of the stack block.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)

set_option maxRecDepth 65536

/-- The state at a service entry. The memory is `tmp` with the return
link pushed on top. -/
structure Call (k : Service) (sp fs : Word) (g : Nat → Word) (tmp : Memory) (obj back : Word)
    (u : State) : Prop where
  /-- The linked entry of the service. -/
  pc : u.pc = k.base
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The only further write is the return link. -/
  mem : u.mem = storeLE 8 tmp (sp - 8) (here + back)
  /-- The stack pointer addresses the link. -/
  top : u.regs 4 = sp - 8
  /-- RDI is the receiver. -/
  obj : u.regs 7 = obj
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, u.regs j = g j

/-- Four KiB under the pushed link is the lowest part of the block. -/
theorem below_eq (sp : Word) : sp - 8 - 4096 = sp + below.1 := by
  rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
