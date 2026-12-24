import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.Spend.BodySpan

/-!
  # The wire writers of the Go BIP143 hash on RV64

  The BIP143 serializer passes its writer to wire.WriteVarBytes for the script
  code. For the hash type SINGLE it passes a second writer to wire.WriteTxOut
  for one output. Their own code stays outside the proof.

  Checked claims:
  * The contract names the registers and the bytes that each call appends.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The library serves both calls for a writer that is a SHA-256 digest. -/
structure WireCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) : Prop where
  /-- WriteVarBytes appends the length and the bytes of a slice. Its error is nil. -/
  script : ∀ (I : Word → Prop) (start : Memory) (msg input : List UInt8) (s : State),
    GoEnter p H depth 56 btcdRV64WriteVarBytesBase btcdRV64WriteVarBytes I start s →
    writerAssert.Table p H s.mem (s.regs 10) →
    GoSink p H ⟨s.regs 2, depth, 56⟩ I (s.regs 11) msg s.mem →
    msg.length + input.length < 2 ^ 60 → s.regs 12 = 0 →
    s.regs 14 = word input.length → input.length ≤ (s.regs 15).toNat →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 13) input.length →
    Clear [(s.regs 11, 120)] (s.regs 13) input.length →
    ShaReply.argument s.mem (s.regs 13) (s.regs 14) = input →
    fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 10 = 0 ∧
      ShaStream.At t.mem (s.regs 11) (msg ++ Script.Sighash.serializeScriptCode input) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 120), (s.regs 2 + 8, 48)] fee s.mem t.mem
  /-- WriteTxOut appends the serialization of one output. Its error is nil. -/
  output : ∀ (I : Word → Prop) (start : Memory) (msg : List UInt8) (s : State),
    GoEnter p H depth 40 btcdRV64WriteTxOutBase btcdRV64WriteTxOut I start s →
    writerAssert.Table p H s.mem (s.regs 10) →
    GoSink p H ⟨s.regs 2, depth, 40⟩ I (s.regs 11) msg s.mem →
    msg.length + (TxRead.slice s.mem (s.regs 14 + 8)).length < 2 ^ 60 →
    s.regs 12 = 0 → s.regs 13 = 0 → (s.regs 14).toNat % 8 = 0 →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 14) 32 →
    Clear [(s.regs 11, 120)] (s.regs 14) 32 →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (readLE s.mem (s.regs 14 + 8) 8)
      (TxRead.count s.mem (s.regs 14 + 8)) →
    Clear [(s.regs 11, 120)] (readLE s.mem (s.regs 14 + 8) 8)
      (TxRead.count s.mem (s.regs 14 + 8)) →
    fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 10 = 0 ∧
      ShaStream.At t.mem (s.regs 11) (msg ++ Codec.encode (TxRead.output s.mem (s.regs 14))) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 120), (s.regs 2 + 8, 32)] fee s.mem t.mem

end BtcLean.Impl.ISA.RV64
