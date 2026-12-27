import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.Spend.BodySpan

/-!
  # The writers that btcd's transaction hashes call on RV64

  calcHashOutputs calls WriteTxOut for each output, calcHashInputScripts calls
  WriteVarBytes for each script, and calcHashInputAmounts calls binary.Write for
  each amount. All three append to a buffer that the caller allocated. The
  library may serve the calls, or their machine code may run.

  Checked claims:
  * The facts stay valid for a caller with more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The descriptor of the type int64, up to its hash and its flags. -/
def int64Type : Word × Array (BitVec 8) :=
  (0x4a1b80, #[
    0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x43, 0x22, 0x29, 0x66, 0x0f, 0x08, 0x08, 0x06])

/-- Every run of the writers appends the serialization of its argument to a
buffer that the caller allocated after `first`. The inputs of the caller
contain `K` with the values of `code`. -/
structure Writers (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (K : Word → Prop) (code : Memory) : Prop where
  /-- WriteTxOut appends the serialization of one output. Its error is nil. -/
  output : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (cost : Nat) (s : State), (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 40 btcdRV64WriteTxOutBase btcdRV64WriteTxOut I start s →
    s.regs 10 = btcdRV64WriterITabBase →
    Mapped btcdRV64WriterITabBase btcdRV64WriterITab s.mem → H.Grown cost first s.mem →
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
    TxRead.count s.mem (s.regs 14 + 8) ≤ (readLE s.mem (s.regs 14 + 24) 8).toNat →
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ Codec.encode (TxRead.output s.mem (s.regs 14)))
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 32)]
        fee s.mem t.mem) s
  /-- WriteVarBytes appends the length and the bytes of a slice. Its error is nil. -/
  script : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg input : List UInt8)
    (cost : Nat) (s : State), (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 56 btcdRV64WriteVarBytesBase btcdRV64WriteVarBytes I start s →
    s.regs 10 = btcdRV64WriterITabBase →
    Mapped btcdRV64WriterITabBase btcdRV64WriterITab s.mem → H.Grown cost first s.mem →
    GoBuffer p H ⟨s.regs 2, depth, 56⟩ I first (s.regs 11) ptr cap msg s.mem →
    s.regs 12 = 0 →
    msg.length + (Script.Sighash.serializeScriptCode input).length ≤ most →
    s.regs 14 = word input.length → input.length ≤ (s.regs 15).toNat →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 13) input.length →
    Clear [(s.regs 11, 40), (ptr, cap.toNat)] (s.regs 13) input.length →
    ShaReply.argument s.mem (s.regs 13) (s.regs 14) = input →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ Script.Sighash.serializeScriptCode input)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 48)]
        fee s.mem t.mem) s
  /-- binary.Write appends an integer of eight bytes in little-endian order. -/
  amount : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (cost : Nat) (s : State), (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 56 btcdRV64BinaryWriteBase btcdRV64BinaryWrite I start s →
    s.regs 10 = btcdRV64WriterITabBase →
    Mapped btcdRV64WriterITabBase btcdRV64WriterITab s.mem → H.Grown cost first s.mem →
    GoBuffer p H ⟨s.regs 2, depth, 56⟩ I first (s.regs 11) ptr cap msg s.mem →
    s.regs 12 = btcdRV64LittleEndianITabBase →
    Mapped btcdRV64LittleEndianITabBase btcdRV64LittleEndianITab s.mem →
    s.regs 13 = btcdRV64ZeroBase → s.regs 14 = int64Type.1 →
    Mapped int64Type.1 int64Type.2 s.mem →
    msg.length + 8 ≤ most → fee ≤ H.room s.mem → (s.regs 15).toNat % 8 = 0 →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 15) 8 →
    Clear [(s.regs 11, 40), (ptr, cap.toNat)] (s.regs 15) 8 →
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 15) 8)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 48)]
        fee s.mem t.mem) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
  {I : Word → Prop} {m : Memory}

/-- The writers serve a caller with more inputs. -/
theorem Writers.widen {K : Word → Prop} {code : Memory}
    (h : Writers p lib H depth most fee K code) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = code x) : Writers p lib H depth most fee I m where
  output J start first ptr cap msg cost s sub' same' :=
    h.output J start first ptr cap msg cost s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)
  script J start first ptr cap msg input cost s sub' same' :=
    h.script J start first ptr cap msg input cost s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)
  amount J start first ptr cap msg cost s sub' same' :=
    h.amount J start first ptr cap msg cost s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)

end BtcLean.Impl.ISA.RV64.SigHashes
