import BtcLean.Impl.ISA.AmountImages
import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.Served

/-!
  # What a caller of binary.Write with an int64 needs on RV64

  calcHashInputAmounts writes the amount of each spent output into a bytes.Buffer.
  The buffer lies in the frame of the caller.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages

/-- Every run of binary.Write with an int64 appends its eight bytes to the
buffer, and its error is nil. A run may use `depth` bytes of stack and takes at
most `fee` from the heap. The buffer holds at most `most` bytes. The inputs of the
caller contain `K` with the values of `code`. -/
def AmountRuns (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (K : Word → Prop) (code : Memory) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (ptr cap : Word) (msg : List UInt8) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 56 btcdRV64BinaryWriteBase btcdRV64BinaryWrite I start s →
    s.regs 10 = btcdRV64WriterITabBase →
    HeldBuffer p H ⟨s.regs 2, depth, 56⟩ I (s.regs 11) ptr cap msg s.mem →
    s.regs 12 = btcdRV64LittleEndianITabBase → s.regs 13 = btcdRV64ZeroBase →
    s.regs 14 = btcdRV64Int64TypeBase → msg.length + 8 ≤ most → fee ≤ H.room s.mem →
    (s.regs 15).toNat % 8 = 0 → Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 15) 8 →
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H (s.regs 11) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 15) 8)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 40), (ptr, cap.toNat), (s.regs 2 + 8, 48)]
        fee s.mem t.mem) s

/-- The fact for a caller with more inputs. -/
theorem AmountRuns.widen {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
    {I K : Word → Prop} {code m : Memory} (h : AmountRuns p lib H depth most fee K code)
    (sub : ∀ x, K x → I x) (same : ∀ x, K x → m x = code x) :
    AmountRuns p lib H depth most fee I m :=
  fun J start ptr cap msg s sub' same' => h J start ptr cap msg s (fun x mem => sub' x (sub x mem))
    fun x mem => (same' x (sub x mem)).trans (same x mem)

end BtcLean.Impl.ISA.RV64
