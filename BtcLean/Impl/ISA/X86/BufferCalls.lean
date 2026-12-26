import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.BufferWrites

/-!
  # The calls of the btcd BIP341 signature hash that use its buffer on x86-64

  The function collects its message with the methods WriteByte and Write of
  bytes.Buffer, with binary.Write and with the wire writers. The code of the two
  methods stays outside the proof. This module states what each of their calls
  needs and what it does.

  Checked claims:
  * The contract names the registers and the bytes that each call appends.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the calls as long as the message has at most `most`
bytes. Each call may use `depth` bytes of stack and takes at most `fee` from
the heap. The buffer is an object that the caller allocated after `first`. -/
structure BufferCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop extends BufferWrites p lib H depth most fee where
  /-- WriteByte appends one byte. -/
  byte : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8) (s : State),
    GoEnter p H depth 24 btcdAMD64BufferWriteByteBase btcdAMD64BufferWriteByte I start s →
    GoBuffer p H ⟨s.regs 4, depth, 24⟩ I first (s.regs 0) ptr cap msg s.mem →
    msg.length + 1 ≤ most → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 0) ptr cap (msg ++ [UInt8.ofBitVec ((s.regs 3).truncate 8)])
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 0, 40), (ptr, cap.toNat), (s.regs 4 + 8, 16)]
        fee s.mem t.mem

end BtcLean.Impl.ISA.X86
