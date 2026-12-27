import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The library calls of btcd's transaction hashes on x86-64

  calcHashPrevOuts and calcHashSequence keep their buffer in their frame and
  call the method Write of bytes.Buffer. calcHashInputAmounts calls
  binary.Write with an int64. The code of both functions stays outside the
  proof. This module states what each call needs and what it does.

  Checked claims:
  * The contract names the registers and the bytes that each call appends.
  * The contract for Write also covers a buffer on the heap.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The descriptor of the type int64, up to its hash and its flags. -/
def int64Type : Word × Array (BitVec 8) :=
  (0x9c8e40, #[
    0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x43, 0x22, 0x29, 0x66, 0x0f, 0x08, 0x08, 0x06])

/-- The library serves the calls as long as the message has at most `most`
bytes. Each call may use `depth` bytes of stack and takes at most `fee` from
the heap. -/
structure SumCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop where
  /-- Write appends a slice to a buffer that the caller may write. -/
  write : ∀ (I : Word → Prop) (start : Memory) (ptr cap : Word) (msg input : List UInt8)
    (s : State),
    GoEnter p H depth 40 btcdAMD64BufferWriteBase btcdAMD64BufferWrite I start s →
    HeldBuffer p H ⟨s.regs 4, depth, 40⟩ I (s.regs 0) ptr cap msg s.mem →
    msg.length + input.length ≤ most → fee ≤ H.room s.mem →
    s.regs 1 = word input.length → input.length ≤ (s.regs 7).toNat →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 3) input.length →
    Clear [(s.regs 0, 40), (ptr, cap.toNat)] (s.regs 3) input.length →
    ShaReply.argument s.mem (s.regs 3) (s.regs 1) = input →
    Answers lib s fun t => Back s t ∧ t.regs 3 = 0 ∧
      Appends p H (s.regs 0) ptr cap (msg ++ input) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 0, 40), (ptr, cap.toNat), (s.regs 4 + 8, 32)]
        fee s.mem t.mem
  /-- binary.Write appends an integer of eight bytes in little-endian order. -/
  amount : ∀ (I : Word → Prop) (start : Memory) (ptr cap : Word) (msg : List UInt8)
    (s : State),
    GoEnter p H depth 56 btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    HeldBuffer p H ⟨s.regs 4, depth, 56⟩ I (s.regs 3) ptr cap msg s.mem →
    s.regs 1 = btcdAMD64LittleEndianITabBase →
    Mapped btcdAMD64LittleEndianITabBase btcdAMD64LittleEndianITab s.mem →
    s.regs 7 = btcdAMD64ZeroBase → s.regs 6 = int64Type.1 → Mapped int64Type.1 int64Type.2 s.mem →
    msg.length + 8 ≤ most → fee ≤ H.room s.mem → (s.regs 8).toNat % 8 = 0 →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 8) 8 →
    Clear [(s.regs 3, 40), (ptr, cap.toNat)] (s.regs 8) 8 →
    Answers lib s fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 8) 8)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 48)]
        fee s.mem t.mem

end BtcLean.Impl.ISA.X86
