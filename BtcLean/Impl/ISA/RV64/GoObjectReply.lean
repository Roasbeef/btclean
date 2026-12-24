import BtcLean.Impl.ISA.RV64.GoObjectCall

/-!
  # The return of the Go allocation of a 32-byte array

  The array is a new buffer, and all its bytes are zero.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The result of the allocation. Execution also resumes at the link. -/
structure ObjectReply (p : Permissions) (H : GoHeap) (s t : State) : Prop where
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The buffer can be read. -/
  read : Span p.readable (t.regs 10) 32
  /-- The buffer can be written. -/
  write : Span p.writable (t.regs 10) 32
  /-- The buffer was free. -/
  fresh : ∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)
  /-- The buffer is now in use. -/
  live : ∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)
  /-- The new bytes are zero. -/
  zero : ∀ i, i < 32 → t.mem (t.regs 10 + word i) = 0
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge 32) s.mem t.mem
  /-- Bytes in use outside the records and the unused stack are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → t.mem x = s.mem x

end BtcLean.Impl.ISA.RV64
