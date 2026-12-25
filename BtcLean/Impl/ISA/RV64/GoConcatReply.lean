import BtcLean.Impl.ISA.GoHeapSafe
import BtcLean.Impl.ISA.RV64.GoConcatCall

/-!
  # The return of runtime.concatstring2 on RV64

  This record describes the state at the return. The proofs do not use the
  message, so the record leaves the result open. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- The return state of the concatenation. -/
structure ConcatReply (H : GoHeap) (s t : State) : Prop where
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge ((s.regs 12).toNat + (s.regs 14).toNat)) s.mem t.mem
  /-- Bytes in use outside the records, the unused stack and the five argument
  slots are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → 40 ≤ (x - (s.regs 2 + 8)).toNat → t.mem x = s.mem x

end BtcLean.Impl.ISA.RV64
