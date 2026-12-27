import BtcLean.Impl.ISA.AmountImages
import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.Served

/-!
  # What a caller of binary.Write with an int64 needs on x86-64

  calcHashInputAmounts writes the amount of each spent output into a bytes.Buffer.
  The buffer lies in the frame of the caller.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- Every run of binary.Write with an int64 appends its eight bytes to the
buffer, and its error is nil. A run may use `depth` bytes of stack and takes at
most `fee` from the heap. The buffer holds at most `most` bytes. The inputs of the
caller contain `K` with the values of `code`. -/
def AmountRuns (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (K : Word → Prop) (code : Memory) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (ptr cap : Word) (msg : List UInt8) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = code x) →
    GoEnter p H depth 56 btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite I start s →
    s.regs 0 = btcdAMD64WriterITabBase →
    HeldBuffer p H ⟨s.regs 4, depth, 56⟩ I (s.regs 3) ptr cap msg s.mem →
    s.regs 1 = btcdAMD64LittleEndianITabBase → s.regs 7 = btcdAMD64ZeroBase →
    s.regs 6 = btcdAMD64Int64TypeBase → msg.length + 8 ≤ most → fee ≤ H.room s.mem →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 8) 8 →
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H (s.regs 3) ptr cap (msg ++ ShaReply.argument s.mem (s.regs 8) 8)
        s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 40), (ptr, cap.toNat), (s.regs 4 + 8, 48)]
        fee s.mem t.mem) s

/-- The fact for a caller with more inputs. -/
theorem AmountRuns.widen {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
    {I K : Word → Prop} {code m : Memory} (h : AmountRuns p lib H depth most fee K code)
    (sub : ∀ x, K x → I x) (same : ∀ x, K x → m x = code x) :
    AmountRuns p lib H depth most fee I m :=
  fun J start ptr cap msg s sub' same' => h J start ptr cap msg s (fun x mem => sub' x (sub x mem))
    fun x mem => (same' x (sub x mem)).trans (same x mem)

end BtcLean.Impl.ISA.X86
