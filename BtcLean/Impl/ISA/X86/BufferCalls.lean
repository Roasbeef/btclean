import BtcLean.Crypto.Secp256k1.TaggedHash
import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.Spend.BodySpan

/-!
  # The calls of the btcd BIP341 signature hash that use its buffer on x86-64

  The function collects its message with the methods WriteByte and Write of
  bytes.Buffer, with binary.Write for integers of four bytes, and with two
  wire writers. At the end it passes the message to chainhash.TaggedHash.
  Their own code stays outside the proof. This module states what each call
  needs and what it does.

  Checked claims:
  * The contract names the registers and the bytes that each call appends.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The library serves the calls as long as the message has at most `most`
bytes. Each call may use `depth` bytes of stack and takes at most `fee` from
the heap. The buffer is an object that the caller allocated after `first`. -/
structure BufferCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop where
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
  /-- binary.Write appends an integer of four bytes in little-endian order. -/
  number : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (s : State),
    GoEnter p H depth 56 btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    GoBuffer p H ⟨s.regs 4, depth, 56⟩ I first (s.regs 3) ptr cap msg s.mem →
    s.regs 1 = btcdAMD64LittleEndianITabBase →
    Mapped btcdAMD64LittleEndianITabBase btcdAMD64LittleEndianITab s.mem →
    s.regs 7 = btcdAMD64ZeroBase →
    s.regs 6 = btcdAMD64Uint32TypeBase ∧
      Mapped btcdAMD64Uint32TypeBase btcdAMD64Uint32Type s.mem ∨
      s.regs 6 = btcdAMD64Int32TypeBase ∧
      Mapped btcdAMD64Int32TypeBase btcdAMD64Int32Type s.mem →
    msg.length + 4 ≤ most → fee ≤ H.room s.mem → (s.regs 8).toNat % 4 = 0 →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 8) 4 →
    Clear [(s.regs 3, 40), (ptr, cap.toNat)] (s.regs 8) 4 →
    Answers lib s fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 8) 4)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 48)]
        fee s.mem t.mem
  /-- WriteOutPoint appends the 36 bytes of an outpoint. -/
  outpoint : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (s : State),
    GoEnter p H depth 40 btcdAMD64WriteOutPointBase btcdAMD64WriteOutPoint I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    GoBuffer p H ⟨s.regs 4, depth, 40⟩ I first (s.regs 3) ptr cap msg s.mem →
    s.regs 1 = 0 → s.regs 7 = 0 →
    msg.length + 36 ≤ most → fee ≤ H.room s.mem → (s.regs 6).toNat % 8 = 0 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 6) 36 →
    Clear [(s.regs 3, 40), (ptr, cap.toNat)] (s.regs 6) 36 →
    Answers lib s fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 6) 36)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 32)]
        fee s.mem t.mem
  /-- WriteTxOut appends the serialization of one output. -/
  output : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (s : State),
    GoEnter p H depth 40 btcdAMD64WriteTxOutBase btcdAMD64WriteTxOut I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    GoBuffer p H ⟨s.regs 4, depth, 40⟩ I first (s.regs 3) ptr cap msg s.mem →
    s.regs 1 = 0 → s.regs 7 = 0 →
    msg.length + (Codec.encode (TxRead.output s.mem (s.regs 6))).length ≤ most →
    fee ≤ H.room s.mem → (s.regs 6).toNat % 8 = 0 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 6) 32 →
    Clear [(s.regs 3, 40), (ptr, cap.toNat)] (s.regs 6) 32 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (readLE s.mem (s.regs 6 + 8) 8)
      (TxRead.count s.mem (s.regs 6 + 8)) →
    Clear [(s.regs 3, 40), (ptr, cap.toNat)] (readLE s.mem (s.regs 6 + 8) 8)
      (TxRead.count s.mem (s.regs 6 + 8)) →
    Answers lib s fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ Codec.encode (TxRead.output s.mem (s.regs 6)))
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 32)]
        fee s.mem t.mem
  /-- TaggedHash returns a pointer to the tagged hash of the only message in a
  list of slices. -/
  tagged : ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 56 btcdAMD64TaggedHashBase btcdAMD64TaggedHash I start s →
    s.regs 0 = btcdAMD64TapSighashTextBase → s.regs 3 = 10 → s.regs 1 = 10 →
    Mapped btcdAMD64TapSighashTextBase btcdAMD64TapSighashText s.mem →
    s.regs 6 = 1 → s.regs 8 = 1 → (s.regs 7).toNat % 8 = 0 →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 7) 24 →
    readLE s.mem (s.regs 7 + 8) 8 = word input.length →
    input.length ≤ (readLE s.mem (s.regs 7 + 16) 8).toNat →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (readLE s.mem (s.regs 7) 8) input.length →
    ShaReply.argument s.mem (readLE s.mem (s.regs 7) 8) (word input.length) = input →
    input.length ≤ most → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Span p.readable (t.regs 0) 32 ∧
      Span p.writable (t.regs 0) 32 ∧
      (∀ i, i < 32 → ¬H.live s.mem (t.regs 0 + word i)) ∧
      (∀ i, i < 32 → H.live t.mem (t.regs 0 + word i)) ∧
      ShaReply.argument t.mem (t.regs 0) 32 = Secp256k1.taggedHash "TapSighash" input ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 48)] fee s.mem t.mem

end BtcLean.Impl.ISA.X86
