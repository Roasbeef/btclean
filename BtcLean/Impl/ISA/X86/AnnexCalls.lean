import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The library call of the btcd annex option on x86-64

  The option of the annex serializes the annex to a buffer with WriteVarBytes
  and hashes the bytes with chainhash.HashB. The code of HashB stays outside the
  proof. This module states what the call needs and what it does.

  Checked claims:
  * The contract names the exact registers, ranges and results of the call.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the call. It may use `depth` bytes of stack and takes at
most `fee` from the heap. The message has at most `most` bytes. -/
structure AnnexCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat) :
    Prop where
  /-- HashB returns the SHA-256 digest of a slice in a new slice. -/
  hash : ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 32 btcdAMD64HashBBase btcdAMD64HashB I start s → input.length ≤ most →
    s.regs 3 = word input.length → input.length ≤ (s.regs 1).toNat →
    Source p H ⟨s.regs 4, depth, 32⟩ s.mem (s.regs 0) input.length →
    ShaReply.argument s.mem (s.regs 0) (s.regs 3) = input → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 0 ≠ 0 ∧ t.regs 3 = 32 ∧ t.regs 1 = 32 ∧
      Span p.readable (t.regs 0) 32 ∧ Span p.writable (t.regs 0) 32 ∧
      (∀ i, i < 32 → ¬H.live s.mem (t.regs 0 + word i)) ∧
      (∀ i, i < 32 → H.live t.mem (t.regs 0 + word i)) ∧
      ShaReply.argument t.mem (t.regs 0) 32 = Sha256.sha256 input ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] fee s.mem t.mem

end BtcLean.Impl.ISA.X86
