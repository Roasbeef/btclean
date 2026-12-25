import BtcLean.Impl.ISA.GoBuffer
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Script.Sighash.Common

/-!
  # The calls of the btcd annex option on RV64

  The option of the annex serializes the annex to a buffer with WriteVarBytes
  and hashes the bytes with chainhash.HashB. Their own code stays outside the
  proof. This module states what each call needs and what it does.

  Checked claims:
  * The contract names the exact registers, ranges and results of each call.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves both calls. Each call may use `depth` bytes of stack and
takes at most `fee` from the heap. The message has at most `most` bytes. -/
structure AnnexCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop where
  /-- WriteVarBytes appends the length and the bytes of a slice to a buffer. -/
  varBytes : ∀ (I : Word → Prop) (start first : Memory) (ptr cap : Word) (msg input : List UInt8)
    (s : State),
    GoEnter p H depth 56 btcdRV64WriteVarBytesBase btcdRV64WriteVarBytes I start s →
    s.regs 10 = btcdRV64WriterITabBase →
    Mapped btcdRV64WriterITabBase btcdRV64WriterITab s.mem →
    GoBuffer p H ⟨s.regs 2, depth, 56⟩ I first (s.regs 11) ptr cap msg s.mem →
    msg.length + (Script.Sighash.serializeScriptCode input).length ≤ most → s.regs 12 = 0 →
    s.regs 14 = word input.length → input.length ≤ (s.regs 15).toNat →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 13) input.length →
    Clear [(s.regs 11, 40), (ptr, cap.toNat)] (s.regs 13) input.length →
    ShaReply.argument s.mem (s.regs 13) (s.regs 14) = input → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ Script.Sighash.serializeScriptCode input)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 48)]
        fee s.mem t.mem
  /-- HashB returns the SHA-256 digest of a slice in a new slice. -/
  hash : ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 32 btcdRV64HashBBase btcdRV64HashB I start s → input.length ≤ most →
    s.regs 11 = word input.length → input.length ≤ (s.regs 12).toNat →
    Source p H ⟨s.regs 2, depth, 32⟩ s.mem (s.regs 10) input.length →
    ShaReply.argument s.mem (s.regs 10) (s.regs 11) = input → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 10 ≠ 0 ∧ t.regs 11 = 32 ∧ t.regs 12 = 32 ∧
      Span p.readable (t.regs 10) 32 ∧ Span p.writable (t.regs 10) 32 ∧
      (∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)) ∧
      (∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)) ∧
      ShaReply.argument t.mem (t.regs 10) 32 = Sha256.sha256 input ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] fee s.mem t.mem

end BtcLean.Impl.ISA.RV64
