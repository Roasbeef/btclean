import BtcLean.Impl.ISA.RV64.ShaWrites
import BtcLean.Impl.ISA.RV64.WireSpot
import BtcLean.Impl.ISA.RV64.WriteRuns

/-!
  # What the Write method behind a Go writer needs on RV64

  Checked claims:
  * A digest has the code and the calls of SHA-256. A buffer has the code of
    its Write method, the fact about every run of this method, and its method
    table.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.Spot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages

/-- The linked address of the Write method. -/
def entry (S : Spot) : Word :=
  match S.kind with
  | .digest => btcdRV64ShaWriteBase
  | .buffer .. => btcdRV64BufferWriteBase

/-- The method table of the writer is valid. -/
def Named (S : Spot) (p : Permissions) (H : GoHeap) (m : Memory) : Prop :=
  match S.kind with
  | .digest => writerAssert.Table p H m S.tab
  | .buffer .. => S.tab = btcdRV64WriterITabBase

/-- The code of the Write method is loaded. The library serves the calls of the
digest with `d` bytes of stack, and every run of the method of the buffer needs
at most as much. -/
def Serves (S : Spot) (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) : Prop :=
  match S.kind with
  | .digest => Linked p S.I S.start (btcdRV64ShaWriteBase, btcdRV64ShaWrite) ∧
      ∃ fee, ShaWrites p lib H d fee
  | .buffer fee most => Linked p S.I S.start (btcdRV64BufferWriteBase, btcdRV64BufferWrite) ∧
      Constant p S.I S.start (btcdRV64WriterITabBase, btcdRV64WriterITab) ∧
      WriteRuns p lib H d most fee S.I S.start

/-- The code and the calls of SHA-256 serve a digest. -/
theorem Serves.hash {S : Spot} {p : Permissions} {lib : Library} {H : GoHeap} {d fee : Nat}
    (plain : S.kind = .digest)
    (code : Linked p S.I S.start (btcdRV64ShaWriteBase, btcdRV64ShaWrite))
    (calls : ShaWrites p lib H d fee) : S.Serves p lib H d := by
  unfold Serves
  rw [plain]
  exact ⟨code, fee, calls⟩

/-- The ranges behind a digest are the same in every memory. -/
theorem still {S : Spot} (plain : S.kind = .digest) (m heap : Memory) :
    S.port.parts heap = S.port.parts m := by
  obtain ⟨sp, depth, g, tab, d, b, kind, I, start⟩ := S
  obtain rfl : kind = .digest := plain
  rfl

end BtcLean.Impl.ISA.RV64.Wire.Spot
