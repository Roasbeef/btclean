import BtcLean.Impl.ISA.RV64.EncodingFresh

/-!
  # The return of an RV64 encoding check

  Both checks return in the same way, with an error value and with the stack
  of the caller in place.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure ErrorAt)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {thread vm back ptr : Word}
  {flags : Script.Flags} {m heap : Memory} {spent : Nat} {sig : List UInt8} {s t : State}

/-- The state after the return of a check. -/
structure Checked (p : Permissions) (H : GoHeap) (a : StackArea) (thread back : Word)
    (fault : Option DerFailure) (spent : Nat) (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 48
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The error value. -/
  outcome : Outcome p H fault (t.regs 10) (t.regs 11) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem
  /-- The slot of the caller's own link is unchanged. -/
  link : ∀ i < 8, t.mem (a.sp + word (48 + i)) = m (a.sp + word (48 + i))

end BtcLean.Impl.ISA.RV64.SigParse
