import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SegwitImages

/-!
  # The library call of btcd's transaction hashes on RV64

  calcHashPrevOuts and calcHashSequence keep their buffer in their frame and
  call the method Write of bytes.Buffer. The code of the method stays outside
  the proof. This module states what a call needs and what it does.

  Checked claims:
  * The contract names the registers and the bytes that the call appends.
  * The contract also covers a buffer on the heap.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the calls as long as the message has at most `most`
bytes. Each call may use `depth` bytes of stack and takes at most `fee` from
the heap. -/
structure SumCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop where
  /-- Write appends a slice to a buffer that the caller may write. -/
  write : ∀ (I : Word → Prop) (start : Memory) (ptr cap : Word) (msg input : List UInt8)
    (s : State),
    GoEnter p H depth 40 btcdRV64BufferWriteBase btcdRV64BufferWrite I start s →
    HeldBuffer p H ⟨s.regs 2, depth, 40⟩ I (s.regs 10) ptr cap msg s.mem →
    msg.length + input.length ≤ most → fee ≤ H.room s.mem →
    s.regs 12 = word input.length → input.length ≤ (s.regs 13).toNat →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 11) input.length →
    Clear [(s.regs 10, 40), (ptr, cap.toNat)] (s.regs 11) input.length →
    ShaReply.argument s.mem (s.regs 11) (s.regs 12) = input →
    Answers lib s fun t => Back s t ∧ t.regs 11 = 0 ∧
      Appends p H (s.regs 10) ptr cap (msg ++ input) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 10, 40), (ptr, cap.toNat), (s.regs 2 + 8, 32)]
        fee s.mem t.mem

end BtcLean.Impl.ISA.RV64
