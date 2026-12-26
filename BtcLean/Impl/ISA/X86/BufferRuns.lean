import BtcLean.Impl.ISA.Spend.BodySpan
import BtcLean.Impl.ISA.X86.BufferScripts

/-!
  # What the Taproot code needs from the writers on x86-64

  The signature hash, the leaf hash and the hash of the annex call WriteVarBytes,
  WriteTxOut, WriteOutPoint and binary.Write for a bytes.Buffer. This module states what a caller
  needs to know about these calls, in every frame whose inputs contain the linked code.
  The library may serve the calls, or their machine code may run.

  Checked claims:
  * A library that serves the calls gives these facts.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- Every run of the writers appends the serialization of its argument to the
buffer, and its error is nil. A run may use `depth` bytes of stack and takes at
most `fee` from the heap. The buffer holds at most `most` bytes. The inputs of the
caller contain `K` with the values of `code`. -/
structure BufferRuns (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (K : Word → Prop) (code : Memory) : Prop where
  /-- WriteVarBytes appends the length and the bytes of a slice. -/
  script : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg input : List UInt8)
    (cost : Nat) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 56 btcdAMD64WriteVarBytesBase btcdAMD64WriteVarBytes I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    H.Grown cost first s.mem →
    GoBuffer p H ⟨s.regs 4, depth, 56⟩ I first (s.regs 3) ptr cap msg s.mem →
    msg.length + (Script.Sighash.serializeScriptCode input).length ≤ most → s.regs 1 = 0 →
    s.regs 6 = word input.length → input.length ≤ (s.regs 8).toNat →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 7) input.length →
    Clear [(s.regs 3, 40), (ptr, cap.toNat)] (s.regs 7) input.length →
    ShaReply.argument s.mem (s.regs 7) (s.regs 6) = input → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ Script.Sighash.serializeScriptCode input)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 48)]
        fee s.mem t.mem) s
  /-- WriteTxOut appends the serialization of one output. -/
  output : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (cost : Nat) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 40 btcdAMD64WriteTxOutBase btcdAMD64WriteTxOut I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    H.Grown cost first s.mem →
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
    TxRead.count s.mem (s.regs 6 + 8) ≤ (readLE s.mem (s.regs 6 + 24) 8).toNat →
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ Codec.encode (TxRead.output s.mem (s.regs 6)))
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 32)]
        fee s.mem t.mem) s
  /-- WriteOutPoint appends the 36 bytes of an outpoint. -/
  outpoint : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (cost : Nat) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 40 btcdAMD64WriteOutPointBase btcdAMD64WriteOutPoint I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    H.Grown cost first s.mem →
    GoBuffer p H ⟨s.regs 4, depth, 40⟩ I first (s.regs 3) ptr cap msg s.mem →
    s.regs 1 = 0 → s.regs 7 = 0 →
    msg.length + 36 ≤ most → fee ≤ H.room s.mem → (s.regs 6).toNat % 8 = 0 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 6) 36 →
    Clear [(s.regs 3, 40), (ptr, cap.toNat)] (s.regs 6) 36 →
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 6) 36)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 32)]
        fee s.mem t.mem) s
  /-- binary.Write appends an integer of four bytes in little-endian order. -/
  number : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (cost : Nat) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 56 btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    H.Grown cost first s.mem →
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
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 8) 4)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 48)]
        fee s.mem t.mem) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
  {I K : Word → Prop} {code m : Memory}

/-- The facts for a caller with more inputs. -/
theorem BufferRuns.widen (h : BufferRuns p lib H depth most fee K code) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = code x) : BufferRuns p lib H depth most fee I m where
  script J start first ptr cap msg input cost s sub' same' :=
    h.script J start first ptr cap msg input cost s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)
  output J start first ptr cap msg cost s sub' same' :=
    h.output J start first ptr cap msg cost s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)
  outpoint J start first ptr cap msg cost s sub' same' :=
    h.outpoint J start first ptr cap msg cost s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)
  number J start first ptr cap msg cost s sub' same' :=
    h.number J start first ptr cap msg cost s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)

/-- A library that serves the calls. -/
theorem BufferScripts.runs (h : BufferScripts p lib H depth most fee) :
    BufferRuns p lib H depth most fee K code where
  script I start first ptr cap msg input _ s _ _ enter tab table _ own short pver size room source
      clear bytes money :=
    (h.script I start first ptr cap msg input s enter tab table own short pver size room source
      clear bytes money).run fun _ h => .done h
  output I start first ptr cap msg _ s _ _ enter tab table _ own pver version short money even row
      clear script apart _ :=
    (h.output I start first ptr cap msg s enter tab table own pver version short money even row
      clear script apart).run fun _ h => .done h
  outpoint I start first ptr cap msg _ s _ _ enter tab table _ own pver version short money even row
      clear :=
    (h.outpoint I start first ptr cap msg s enter tab table own pver version short money even row
      clear).run fun _ h => .done h
  number I start first ptr cap msg _ s _ _ enter tab table _ own order method zero type short money
      even value clear :=
    (h.number I start first ptr cap msg s enter tab table own order method zero type short money
      even value clear).run fun _ h => .done h

end BtcLean.Impl.ISA.X86
