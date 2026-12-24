import BtcLean.Impl.ISA.RV64.ParseCallEntry

/-!
  # The return of the two RV64 parse calls

  Each function answers in the low byte of one register whether the bytes
  parse.
-/

namespace BtcLean.Impl.ISA.RV64.Ecdsa

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The state after the return. -/
structure ParseReply (H : GoHeap) (V : Service) (c : Call) (answer : Bool) (m : Memory)
    (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The low byte of the result register is the answer. -/
  bit : t.regs 10 &&& 0xff = if answer then 1 else 0
  /-- At most the fee was taken from the heap. -/
  grown : H.Grown V.fee m t.mem
  /-- Safe bytes outside the argument slots are unchanged. The caller's link
  slot is such a byte. -/
  kept : ∀ x, H.Safe c.sp m x → 24 ≤ (x - (c.sp + 8)).toNat → t.mem x = m x

end BtcLean.Impl.ISA.RV64.Ecdsa
