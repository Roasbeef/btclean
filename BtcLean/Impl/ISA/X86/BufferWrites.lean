import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The Write method of bytes.Buffer on x86-64

  btcd's Taproot code collects its messages in buffers, partly through the
  wire writers. The code of the method stays outside the proof. This module
  states what a call needs and what it does.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the method as long as the message has at most `most`
bytes. A call may use `depth` bytes of stack and takes at most `fee` from the
heap. The buffer is an object that the caller allocated after `first`. -/
structure BufferWrites (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop where
  /-- Write appends a slice. -/
  write : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg input : List UInt8)
    (s : State),
    GoEnter p H depth 40 btcdAMD64BufferWriteBase btcdAMD64BufferWrite I start s →
    GoBuffer p H ⟨s.regs 4, depth, 40⟩ I first (s.regs 0) ptr cap msg s.mem →
    msg.length + input.length ≤ most → fee ≤ H.room s.mem →
    s.regs 1 = word input.length → input.length ≤ (s.regs 7).toNat →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 3) input.length →
    Clear [(s.regs 0, 40), (ptr, cap.toNat)] (s.regs 3) input.length →
    ShaReply.argument s.mem (s.regs 3) (s.regs 1) = input →
    Answers lib s fun t => Back s t ∧ t.regs 3 = 0 ∧
      Appends p H (s.regs 0) ptr cap (msg ++ input) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 0, 40), (ptr, cap.toNat), (s.regs 4 + 8, 32)]
        fee s.mem t.mem

end BtcLean.Impl.ISA.X86
