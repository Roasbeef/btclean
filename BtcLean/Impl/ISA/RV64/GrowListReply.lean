import BtcLean.Impl.ISA.RV64.GrowListCall

/-!
  # The return of growslice for the script list on RV64

  For a full list of two entries growslice doubles the capacity to four. The
  new array fills the size class of 96 bytes. The routine may store its
  arguments in the space that the caller reserves for them. This record
  contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The return of growslice. Only the stack pointer and the goroutine register
are known to survive. -/
structure GrowListReply (p : Permissions) (H : GoHeap) (s t : State) : Prop where
  /-- Execution resumes at the link. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The new length and the new capacity. -/
  size : t.regs 11 = 3 ∧ t.regs 12 = 4
  /-- The new array is aligned. -/
  aligned : (t.regs 10).toNat % 8 = 0
  /-- It can be read. -/
  read : Span p.readable (t.regs 10) 96
  /-- It can be written. -/
  write : Span p.writable (t.regs 10) 96
  /-- It was free. -/
  fresh : ∀ i, i < 96 → ¬H.live s.mem (t.regs 10 + word i)
  /-- It is now in use. -/
  live : ∀ i, i < 96 → H.live t.mem (t.regs 10 + word i)
  /-- It starts with the two old headers. -/
  copied : ∀ i, i < 48 → t.mem (t.regs 10 + word i) = s.mem (s.regs 10 + word i)
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge 96) s.mem t.mem
  /-- Bytes in use outside the records, the unused stack and the argument space
  are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → 40 ≤ (x - (s.regs 2 + word 8)).toNat →
    t.mem x = s.mem x

end BtcLean.Impl.ISA.RV64
