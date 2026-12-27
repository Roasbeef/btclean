import BtcLean.Impl.ISA.X86.GoSlices
import BtcLean.Impl.ISA.X86.GrowCalls

/-!
  # What the growth of a bytes.Buffer needs on x86-64

  The methods Write and WriteByte call grow, and grow calls growSlice. This
  module lists the linked code of the three functions, the constants and the
  runtime calls that remain outside the proof.
-/

namespace BtcLean.Impl.ISA.X86.BufferGrow

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code that grow runs or enters. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64BufferGrowBase, btcdAMD64BufferGrow),
    (btcdAMD64BufferGrowSliceBase, btcdAMD64BufferGrowSlice),
    (btcdAMD64BufferGrowSliceDeferBase, btcdAMD64BufferGrowSliceDefer),
    (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice),
    (btcdAMD64MemClearBase, btcdAMD64MemClear),
    (btcdAMD64GoRecoverBase, btcdAMD64GoRecover),
    (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice),
    (btcdAMD64MemmoveBase, btcdAMD64Memmove)]

/-- The code, the constants and the services. A runtime call may use `d` bytes
of stack. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The code. -/
  texts : ∀ t ∈ texts, Linked p I start t
  /-- The descriptor of a byte. -/
  byte : Constant p I start (btcdAMD64ByteTypeBase, btcdAMD64ByteType)
  /-- The flag of the write barrier. -/
  barrier : Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4
  /-- The write barrier is off. -/
  off : readLE start btcdAMD64Barrier 4 = 0
  /-- growslice serves the append to a nil slice. -/
  grows : GrowsBytes p lib H d
  /-- memclrNoHeapPointers clears a new array. -/
  clears : Clears p lib H
  /-- There is no panic. -/
  recovers : Recovers p lib H d
  /-- makeslice allocates a small array. -/
  slices : Slices p lib H d
  /-- memmove copies the old bytes. -/
  copies : Copies p lib H

end BtcLean.Impl.ISA.X86.BufferGrow
