import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.RV64.Access

/-!
  # The return of the Go allocation of a 20-byte array on RV64

  The array is a new buffer. Its contents are not needed, because the caller
  overwrites all of it. This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The result of the allocation. Only the stack pointer and the goroutine
register are known to survive. -/
structure HashObjectReply (p : Permissions) (H : GoHeap) (s t : State) : Prop where
  /-- Execution resumes at the link. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The buffer can be read. -/
  read : Span p.readable (t.regs 10) 20
  /-- The buffer can be written. -/
  write : Span p.writable (t.regs 10) 20
  /-- The buffer was free. -/
  fresh : ∀ i, i < 20 → ¬H.live s.mem (t.regs 10 + word i)
  /-- The buffer is now in use. -/
  live : ∀ i, i < 20 → H.live t.mem (t.regs 10 + word i)
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge 20) s.mem t.mem
  /-- Bytes in use outside the records, the unused stack and the word for the
  spilled argument are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → 8 ≤ (x - (s.regs 2 + word 8)).toNat → t.mem x = s.mem x

end BtcLean.Impl.ISA.RV64
