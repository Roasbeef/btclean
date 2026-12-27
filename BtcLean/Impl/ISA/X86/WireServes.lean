import BtcLean.Impl.ISA.WirePort
import BtcLean.Impl.ISA.X86.GoLayout
import BtcLean.Impl.ISA.X86.ShaWrites
import BtcLean.Impl.ISA.X86.WriteRuns

/-!
  # What the Write method behind a Go writer needs on x86-64

  Checked claims:
  * A digest has the code and the calls of SHA-256. A buffer has the code of
    its Write method, the fact about every run of this method, and its method
    table.
-/

namespace BtcLean.Impl.ISA.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86

namespace Sink

/-- The linked address of the Write method. -/
def entry : Sink → Word
  | .digest => btcdAMD64ShaWriteBase
  | .buffer .. => btcdAMD64BufferWriteBase

/-- The Write method lies at a canonical address. -/
theorem entry_low (k : Sink) : k.entry.toNat < 2 ^ 47 := by
  unfold entry
  split <;> decide

end Sink

namespace Port

/-- The bytes that a routine with a frame at `sp` may write. It was called in
the memory `m`. -/
def area (w : Port) (m : Memory) (L : Layout) (sp : Word) : List (Word × Nat) :=
  w.parts m ++ (w.owns ++ L.area sp)

/-- The method table of the writer is valid. -/
def Named (w : Port) (p : Permissions) (H : GoHeap) (m : Memory) : Prop :=
  match w.kind with
  | .digest => writerAssert.Table p H m w.tab
  | .buffer .. => w.tab = btcdAMD64WriterITabBase

/-- The code of the Write method is loaded. The library serves the calls of the
digest with `d` bytes of stack, and every run of the method of the buffer needs
at most as much. -/
def Serves (w : Port) (p : Permissions) (lib : X86.Library) (H : GoHeap) (d : Nat)
    (I : Word → Prop) (start : Memory) : Prop :=
  match w.kind with
  | .digest => Linked p I start (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite) ∧
      ∃ fee, ShaWrites p lib H d fee
  | .buffer fee most => Linked p I start (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite) ∧
      Constant p I start (btcdAMD64WriterITabBase, btcdAMD64WriterITab) ∧
      WriteRuns p lib H d most fee I start

end Port

end BtcLean.Impl.ISA.Wire
