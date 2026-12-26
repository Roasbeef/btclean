import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.X86.SegwitNested

/-!
  # The wire writers that btcd's transaction hashes call on x86-64

  calcHashOutputs calls WriteTxOut for each output, and calcHashInputScripts
  calls WriteVarBytes for each script. Both writers append to a buffer that the
  caller allocated. The caller proves these facts from the linked code of the
  writers.

  Checked claims:
  * The facts stay valid for a caller with more inputs.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- Every run of both writers appends the serialization of its argument to a
buffer that the caller allocated after `first`. The inputs of the caller
contain `K` with the values of `code`. -/
structure Writers (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (K : Word → Prop) (code : Memory) : Prop where
  /-- WriteTxOut appends the serialization of one output. Its error is nil. -/
  output : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg : List UInt8)
    (s : State), (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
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
    TxRead.count s.mem (s.regs 6 + 8) ≤ (readLE s.mem (s.regs 6 + 24) 8).toNat →
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ Codec.encode (TxRead.output s.mem (s.regs 6)))
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 32)]
        fee s.mem t.mem) s
  /-- WriteVarBytes appends the length and the bytes of a slice. Its error is nil. -/
  script : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg input : List UInt8)
    (s : State), (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 56 btcdAMD64WriteVarBytesBase btcdAMD64WriteVarBytes I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem →
    GoBuffer p H ⟨s.regs 4, depth, 56⟩ I first (s.regs 3) ptr cap msg s.mem →
    s.regs 1 = 0 →
    msg.length + (Script.Sighash.serializeScriptCode input).length ≤ most →
    s.regs 6 = word input.length → input.length ≤ (s.regs 8).toNat →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 7) input.length →
    Clear [(s.regs 3, 40), (ptr, cap.toNat)] (s.regs 7) input.length →
    ShaReply.argument s.mem (s.regs 7) (s.regs 6) = input →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ Script.Sighash.serializeScriptCode input)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 48)]
        fee s.mem t.mem) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
  {I : Word → Prop} {m : Memory}

/-- The writers serve a caller with more inputs. -/
theorem Writers.widen {K : Word → Prop} {code : Memory}
    (h : Writers p lib H depth most fee K code) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = code x) : Writers p lib H depth most fee I m where
  output J start first ptr cap msg s sub' same' := h.output J start first ptr cap msg s
    (fun x mem => sub' x (sub x mem)) fun x mem => (same' x (sub x mem)).trans (same x mem)
  script J start first ptr cap msg input s sub' same' :=
    h.script J start first ptr cap msg input s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)

end BtcLean.Impl.ISA.X86.SigHashes
