import BtcLean.Impl.ISA.RV64.GoClassifyCall

/-!
  # The return of errors.As in RV64 CHECKSIG

  The answer says whether the error is a script error. In that case the call
  also copies the error to the new object. btcd does not read this copy.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The state after errors.As returns. -/
structure ClassifyReply (H : GoHeap) (E : Service) (sp thread back tag target : Word)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = back
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = sp
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The low byte of the result register is the answer. -/
  bit : t.regs 10 &&& 0xff = if tag = btcdRV64ErrorITabBase then 1 else 0
  /-- At most the fee was taken from the heap. -/
  grown : H.Grown E.fee m t.mem
  /-- Safe bytes outside the argument slots and the new object are unchanged.
  The caller's link slot is such a byte. -/
  kept : ∀ x, H.Safe sp m x → 32 ≤ (x - (sp + 8)).toNat → 24 ≤ (x - target).toNat →
    t.mem x = m x

end BtcLean.Impl.ISA.RV64
