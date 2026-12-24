import BtcLean.Impl.ISA.RV64.GoByteSliceCall

/-!
  # The return of the Go byte-slice allocation

  The result is a buffer that contains no byte in use.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The return of the allocation. Only the stack pointer and the goroutine
register are known to survive. -/
structure SliceReply (p : Permissions) (H : GoHeap) (cap : Nat) (s t : State) : Prop where
  /-- Execution resumes at the link. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The buffer can be read. -/
  read : Span p.readable (t.regs 10) cap
  /-- The buffer can be written. -/
  write : Span p.writable (t.regs 10) cap
  /-- The buffer was free. -/
  fresh : ∀ i, i < cap → ¬H.live s.mem (t.regs 10 + BitVec.ofNat 64 i)
  /-- The buffer is now in use. -/
  live : ∀ i, i < cap → H.live t.mem (t.regs 10 + BitVec.ofNat 64 i)
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge cap) s.mem t.mem
  /-- Bytes in use outside the records and the unused stack are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → t.mem x = s.mem x

end BtcLean.Impl.ISA.RV64
