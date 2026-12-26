import BtcLean.Crypto.Secp256k1.TaggedHash
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.BufferWrites

/-!
  # The calls of the btcd BIP341 signature hash that use its buffer on x86-64

  The function collects its message with the methods WriteByte and Write of
  bytes.Buffer, with binary.Write and with the wire writers. At the end it passes
  the message to chainhash.TaggedHash.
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
