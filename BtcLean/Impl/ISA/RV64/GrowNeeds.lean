import BtcLean.Impl.ISA.RV64.GrowCalls
import BtcLean.Impl.ISA.RV64.MethodCopy

/-!
  # What the method grow of bytes.Buffer needs on RV64

  The method runs its own code and that of bytes.growSlice. The runtime
  allocates, clears and copies.
-/

namespace BtcLean.Impl.ISA.RV64.BufferGrow

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code that grow runs or enters. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64BufferGrowBase, btcdRV64BufferGrow),
    (btcdRV64BufferGrowSliceBase, btcdRV64BufferGrowSlice),
    (btcdRV64BufferGrowSliceDeferBase, btcdRV64BufferGrowSliceDefer),
    (btcdRV64GrowSliceBase, btcdRV64GrowSlice),
    (btcdRV64MemClearBase, btcdRV64MemClear),
    (btcdRV64GoRecoverBase, btcdRV64GoRecover),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice),
    (btcdRV64MemmoveBase, btcdRV64Memmove)]

/-- The code, the constants and the services. A runtime call may use `d` bytes
of stack. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code. -/
  texts : ∀ t ∈ texts, Linked p I start t
  /-- The descriptor of a byte. -/
  byte : Constant p I start (btcdRV64ByteTypeBase, btcdRV64ByteType)
  /-- The write barrier is off. -/
  quiet : Method.Quiet p I start
  /-- growslice serves the append to a nil slice. -/
  grows : GrowsBytes p lib H d
  /-- memclrNoHeapPointers clears a new array. -/
  clears : Clears p lib H
  /-- There is no panic. -/
  recovers : Recovers p lib H d
  /-- makeslice allocates a small array. -/
  makes : MakesBytes p lib H d
  /-- memmove copies the old bytes. -/
  moves : Moves p lib

end BtcLean.Impl.ISA.RV64.BufferGrow
