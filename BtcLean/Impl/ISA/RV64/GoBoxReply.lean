import BtcLean.Impl.ISA.RV64.GoBoxCall

/-!
  # The return of the Go conversion of a script error

  runtime.convT copies the three words of the error to a new heap object.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the conversion returns. -/
structure BoxReply (p : Permissions) (H : GoHeap) (s t : State) : Prop where
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The object is aligned and can be read. -/
  read : (t.regs 10).toNat % 8 = 0 ∧ Span p.readable (t.regs 10) 24
  /-- The object was free. -/
  fresh : ∀ i, i < 24 → ¬H.live s.mem (t.regs 10 + word i)
  /-- The object is now in use. -/
  live : ∀ i, i < 24 → H.live t.mem (t.regs 10 + word i)
  /-- It holds a copy of the error. -/
  copied : ∀ i, i < 24 → t.mem (t.regs 10 + word i) = s.mem (s.regs 11 + word i)
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge 24) s.mem t.mem
  /-- Bytes in use outside the records, the unused stack and the two argument
  slots are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → 16 ≤ (x - (s.regs 2 + 8)).toNat → t.mem x = s.mem x

end BtcLean.Impl.ISA.RV64
