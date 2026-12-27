import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.TaprootImages

/-!
  # The methods Write and WriteByte of bytes.Buffer on RV64

  btcd's Taproot code and its wire writers collect their messages in buffers.
  This module states what a call of the two methods needs and what every run
  does. The callers use these facts, and the linked code gives them.

  Checked claims:
  * The facts also hold for a caller with more inputs.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Every run of a method appends to the buffer, as long as the message has at
most `most` bytes. A run may use `depth` bytes of stack and takes at most `fee`
from the heap. The inputs of the caller contain `K` with the values of `code`. -/
structure WriteRuns (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (K : Word → Prop) (code : Memory) : Prop where
  /-- Write appends a slice. -/
  write : ∀ (I : Word → Prop) (start : Memory) (ptr cap : Word) (msg input : List UInt8)
    (s : State), (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 40 btcdRV64BufferWriteBase btcdRV64BufferWrite I start s →
    HeldBuffer p H ⟨s.regs 2, depth, 40⟩ I (s.regs 10) ptr cap msg s.mem →
    msg.length + input.length ≤ most → fee ≤ H.room s.mem →
    s.regs 12 = word input.length → input.length ≤ (s.regs 13).toNat →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 11) input.length →
    Clear [(s.regs 10, 40), (ptr, cap.toNat)] (s.regs 11) input.length →
    ShaReply.argument s.mem (s.regs 11) (s.regs 12) = input →
    Served p lib (fun t => Back s t ∧ t.regs 11 = 0 ∧
      Appends p H (s.regs 10) ptr cap (msg ++ input) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 10, 40), (ptr, cap.toNat), (s.regs 2 + 8, 32)]
        fee s.mem t.mem) s
  /-- WriteByte appends the low byte of its argument. -/
  byte : ∀ (I : Word → Prop) (start : Memory) (ptr cap : Word) (msg : List UInt8) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 24 btcdRV64BufferWriteByteBase btcdRV64BufferWriteByte I start s →
    HeldBuffer p H ⟨s.regs 2, depth, 24⟩ I (s.regs 10) ptr cap msg s.mem →
    msg.length + 1 ≤ most → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 10) ptr cap (msg ++ [UInt8.ofBitVec ((s.regs 11).truncate 8)])
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 10, 40), (ptr, cap.toNat), (s.regs 2 + 8, 16)]
        fee s.mem t.mem) s

/-- The facts for a caller with more inputs. -/
theorem WriteRuns.widen {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
    {I K : Word → Prop} {code m : Memory} (h : WriteRuns p lib H depth most fee K code)
    (sub : ∀ x, K x → I x) (same : ∀ x, K x → m x = code x) :
    WriteRuns p lib H depth most fee I m where
  write J start ptr cap msg input s sub' same' :=
    h.write J start ptr cap msg input s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)
  byte J start ptr cap msg s sub' same' :=
    h.byte J start ptr cap msg s (fun x mem => sub' x (sub x mem))
      fun x mem => (same' x (sub x mem)).trans (same x mem)

end BtcLean.Impl.ISA.RV64
