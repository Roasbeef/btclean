import BtcLean.Impl.ISA.X86.BufferWrites
import BtcLean.Impl.ISA.X86.ShaWrites
import BtcLean.Impl.ISA.X86.WirePort

/-!
  # What the Write method behind a Go writer needs on x86-64

  Checked claims:
  * A digest has the code and the calls of SHA-256. A buffer has the code of
    its Write method, the call contract of this method, and its method table.
-/

namespace BtcLean.Impl.ISA.X86.Wire.Port

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The method table of the writer is valid. -/
def Named (w : Port) (p : Permissions) (H : GoHeap) (m : Memory) : Prop :=
  match w.kind with
  | .digest => writerAssert.Table p H m w.tab
  | .buffer .. => w.tab = btcdAMD64WriterITabBase

/-- The code of the Write method is loaded, and the library serves its calls
with `d` bytes of stack. -/
def Serves (w : Port) (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop :=
  match w.kind with
  | .digest => Linked p I start (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite) ∧
      ∃ fee, ShaWrites p lib H d fee
  | .buffer fee most _ => Linked p I start (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite) ∧
      Constant p I start (btcdAMD64WriterITabBase, btcdAMD64WriterITab) ∧
      BufferWrites p lib H d most fee

end BtcLean.Impl.ISA.X86.Wire.Port
