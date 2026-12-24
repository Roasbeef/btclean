import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.EncodingFresh
import BtcLean.Impl.ISA.RV64.OpCheckSigCall

/-!
  # The script error of the RV64 CHECKSIG opcode

  A signature that breaks a DER rule stops the script. The opcode returns the
  script error of the encoding check to its caller.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend (DerFailure)

/-- The state after the opcode returned a script error. -/
structure Rejected (p : Permissions) (H : GoHeap) (a : StackArea) (c : Call)
    (failure : DerFailure) (spent : Nat) (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link of the opcode. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 1056
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The return link in the caller's frame is unchanged. -/
  outer : readLE t.mem (a.sp + 1056) 8 = c.outer
  /-- The interface value of the script error, in a new heap object. -/
  outcome : SigParse.Outcome p H (some failure) (t.regs 10) (t.regs 11) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem

end BtcLean.Impl.ISA.RV64.OpCheckSig
