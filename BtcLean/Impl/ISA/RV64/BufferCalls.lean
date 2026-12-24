import BtcLean.Crypto.Secp256k1.TaggedHash
import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.Spend.BodySpan

/-!
  # The calls of the btcd BIP341 signature hash that use its buffer on RV64

  The function collects its message with the methods WriteByte and Write of
  bytes.Buffer, with binary.Write for integers of four bytes, and with two
  wire writers. At the end it passes the message to chainhash.TaggedHash.
  Their own code stays outside the proof. This module states what each call
  needs and what it does.

  Checked claims:
  * The contract names the registers and the bytes that each call appends.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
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
    GoEnter p H depth 24 btcdRV64BufferWriteByteBase btcdRV64BufferWriteByte I start s →
    GoBuffer p H ⟨s.regs 2, depth, 24⟩ I first (s.regs 10) ptr cap msg s.mem →
    msg.length + 1 ≤ most → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 10) ptr cap (msg ++ [UInt8.ofBitVec ((s.regs 11).truncate 8)])
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 10, 40), (ptr, cap.toNat), (s.regs 2 + 8, 16)]
        fee s.mem t.mem
  /-- Write appends a slice. -/
  write : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg input : List UInt8)
    (s : State),
    GoEnter p H depth 40 btcdRV64BufferWriteBase btcdRV64BufferWrite I start s →
    GoBuffer p H ⟨s.regs 2, depth, 40⟩ I first (s.regs 10) ptr cap msg s.mem →
    msg.length + input.length ≤ most → fee ≤ H.room s.mem →
    s.regs 12 = word input.length → input.length ≤ (s.regs 13).toNat →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 11) input.length →
    Clear [(s.regs 10, 40), (ptr, cap.toNat)] (s.regs 11) input.length →
    ShaReply.argument s.mem (s.regs 11) (s.regs 12) = input →
    Answers lib s fun t => Back s t ∧ t.regs 11 = 0 ∧
      Appends p H (s.regs 10) ptr cap (msg ++ input) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 10, 40), (ptr, cap.toNat), (s.regs 2 + 8, 32)]
        fee s.mem t.mem
  /-- binary.Write appends an integer of four bytes in little-endian order. -/
  number : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (s : State),
    GoEnter p H depth 56 btcdRV64BinaryWriteBase btcdRV64BinaryWrite I start s →
    s.regs 10 = btcdRV64WriterITabBase →
    Mapped btcdRV64WriterITabBase btcdRV64WriterITab s.mem →
    GoBuffer p H ⟨s.regs 2, depth, 56⟩ I first (s.regs 11) ptr cap msg s.mem →
    s.regs 12 = btcdRV64LittleEndianITabBase →
    Mapped btcdRV64LittleEndianITabBase btcdRV64LittleEndianITab s.mem →
    s.regs 13 = btcdRV64ZeroBase →
    s.regs 14 = btcdRV64Uint32TypeBase ∧
      Mapped btcdRV64Uint32TypeBase btcdRV64Uint32Type s.mem ∨
      s.regs 14 = btcdRV64Int32TypeBase ∧
      Mapped btcdRV64Int32TypeBase btcdRV64Int32Type s.mem →
    msg.length + 4 ≤ most → fee ≤ H.room s.mem → (s.regs 15).toNat % 4 = 0 →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 15) 4 →
    Clear [(s.regs 11, 40), (ptr, cap.toNat)] (s.regs 15) 4 →
    Answers lib s fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 15) 4)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 48)]
        fee s.mem t.mem
  /-- WriteOutPoint appends the 36 bytes of an outpoint. -/
  outpoint : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (s : State),
    GoEnter p H depth 40 btcdRV64WriteOutPointBase btcdRV64WriteOutPoint I start s →
    s.regs 10 = btcdRV64WriterITabBase →
    Mapped btcdRV64WriterITabBase btcdRV64WriterITab s.mem →
    GoBuffer p H ⟨s.regs 2, depth, 40⟩ I first (s.regs 11) ptr cap msg s.mem →
    s.regs 12 = 0 → s.regs 13 = 0 →
    msg.length + 36 ≤ most → fee ≤ H.room s.mem → (s.regs 14).toNat % 8 = 0 →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 14) 36 →
    Clear [(s.regs 11, 40), (ptr, cap.toNat)] (s.regs 14) 36 →
    Answers lib s fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 14) 36)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 32)]
        fee s.mem t.mem
  /-- WriteTxOut appends the serialization of one output. -/
  output : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (s : State),
    GoEnter p H depth 40 btcdRV64WriteTxOutBase btcdRV64WriteTxOut I start s →
    s.regs 10 = btcdRV64WriterITabBase →
    Mapped btcdRV64WriterITabBase btcdRV64WriterITab s.mem →
    GoBuffer p H ⟨s.regs 2, depth, 40⟩ I first (s.regs 11) ptr cap msg s.mem →
    s.regs 12 = 0 → s.regs 13 = 0 →
    msg.length + (Codec.encode (TxRead.output s.mem (s.regs 14))).length ≤ most →
    fee ≤ H.room s.mem → (s.regs 14).toNat % 8 = 0 →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 14) 32 →
    Clear [(s.regs 11, 40), (ptr, cap.toNat)] (s.regs 14) 32 →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (readLE s.mem (s.regs 14 + 8) 8)
      (TxRead.count s.mem (s.regs 14 + 8)) →
    Clear [(s.regs 11, 40), (ptr, cap.toNat)] (readLE s.mem (s.regs 14 + 8) 8)
      (TxRead.count s.mem (s.regs 14 + 8)) →
    Answers lib s fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ Codec.encode (TxRead.output s.mem (s.regs 14)))
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 32)]
        fee s.mem t.mem
  /-- TaggedHash returns a pointer to the tagged hash of the only message in a
  list of slices. -/
  tagged : ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 56 btcdRV64TaggedHashBase btcdRV64TaggedHash I start s →
    s.regs 10 = btcdRV64TapSighashTextBase → s.regs 11 = 10 → s.regs 12 = 10 →
    Mapped btcdRV64TapSighashTextBase btcdRV64TapSighashText s.mem →
    s.regs 14 = 1 → s.regs 15 = 1 → (s.regs 13).toNat % 8 = 0 →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 13) 24 →
    readLE s.mem (s.regs 13 + 8) 8 = word input.length →
    input.length ≤ (readLE s.mem (s.regs 13 + 16) 8).toNat →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (readLE s.mem (s.regs 13) 8) input.length →
    ShaReply.argument s.mem (readLE s.mem (s.regs 13) 8) (word input.length) = input →
    input.length ≤ most → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Span p.readable (t.regs 10) 32 ∧
      Span p.writable (t.regs 10) 32 ∧
      (∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)) ∧
      (∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)) ∧
      ShaReply.argument t.mem (t.regs 10) 32 = Secp256k1.taggedHash "TapSighash" input ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 48)] fee s.mem t.mem

end BtcLean.Impl.ISA.RV64
