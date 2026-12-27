import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.Spend.BodySpan

/-!
  # The wire writers of the Go BIP143 hash on x86-64

  The BIP143 serializer passes its writer to wire.WriteVarBytes for the script
  code. For the hash type SINGLE it passes a second writer to wire.WriteTxOut
  for one output. Their own code stays outside the proof.

  Checked claims:
  * The contract names the registers and the bytes that each call appends.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The library serves both calls for a writer that is a SHA-256 digest. -/
structure WireCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) : Prop where
  /-- WriteVarBytes appends the length and the bytes of a slice. Its error is nil. -/
  script : ∀ (I : Word → Prop) (start : Memory) (msg input : List UInt8) (s : State),
    GoEnter p H depth 56 btcdAMD64WriteVarBytesBase btcdAMD64WriteVarBytes I start s →
    writerAssert.Table p H s.mem (s.regs 0) →
    GoSink p H ⟨s.regs 4, depth, 56⟩ I (s.regs 3) msg s.mem →
    msg.length + input.length < 2 ^ 60 → s.regs 1 = 0 →
    s.regs 6 = word input.length →
    input.length ≤ (s.regs 8).toNat ∧ (s.regs 8).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 7) input.length →
    Clear [(s.regs 3, 120)] (s.regs 7) input.length →
    ShaReply.argument s.mem (s.regs 7) (s.regs 6) = input →
    fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 0 = 0 ∧
      ShaStream.At t.mem (s.regs 3) (msg ++ Script.Sighash.serializeScriptCode input) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 120), (s.regs 4 + 8, 48)] fee s.mem t.mem
  /-- WriteTxOut appends the serialization of one output. Its error is nil. -/
  output : ∀ (I : Word → Prop) (start : Memory) (msg : List UInt8) (s : State),
    GoEnter p H depth 40 btcdAMD64WriteTxOutBase btcdAMD64WriteTxOut I start s →
    writerAssert.Table p H s.mem (s.regs 0) →
    GoSink p H ⟨s.regs 4, depth, 40⟩ I (s.regs 3) msg s.mem →
    msg.length + (TxRead.slice s.mem (s.regs 6 + 8)).length < 2 ^ 60 →
    s.regs 1 = 0 → s.regs 7 = 0 → (s.regs 6).toNat % 8 = 0 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 6) 32 →
    Clear [(s.regs 3, 120)] (s.regs 6) 32 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (readLE s.mem (s.regs 6 + 8) 8)
      (TxRead.count s.mem (s.regs 6 + 8)) →
    Clear [(s.regs 3, 120)] (readLE s.mem (s.regs 6 + 8) 8)
      (TxRead.count s.mem (s.regs 6 + 8)) →
    fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 0 = 0 ∧
      ShaStream.At t.mem (s.regs 3) (msg ++ Codec.encode (TxRead.output s.mem (s.regs 6))) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 120), (s.regs 4 + 8, 32)] fee s.mem t.mem

end BtcLean.Impl.ISA.X86
