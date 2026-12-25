import BtcLean.Impl.ISA.X86.GoSlices
import BtcLean.Impl.ISA.X86.WireNeeds
import BtcLean.Impl.ISA.X86.WirePool

/-!
  # What btcd's serializer relies on, on x86-64

  The serializer runs its own code, the methods of the digest, and the runtime
  functions that lend buffers.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages

/-- The code around the wire writers. -/
def lendTexts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64TxEncodeBase, btcdAMD64TxEncode),
    (btcdAMD64TxEncodeDeferBase, btcdAMD64TxEncodeDefer),
    (btcdAMD64SelectRecvBase, btcdAMD64SelectRecv),
    (btcdAMD64SelectSendBase, btcdAMD64SelectSend),
    (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice)]

/-- The code is loaded, and the library serves the calls with `d` bytes of
stack. -/
structure Lends (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop extends Needs p lib H d fee I start where
  /-- The code around the writers. -/
  outer : ∀ t ∈ lendTexts, Linked p I start t
  /-- The pool of buffers. -/
  pool : Pool p lib H d
  /-- The allocator. -/
  slices : Slices p lib H d
  /-- The descriptor of the element type. -/
  byte : Constant p I start (GoElement.byte.base, GoElement.byte.image)
  /-- The variable that holds the channel. -/
  cell : Span (fun x => p.readable x ∧ I x) btcdAMD64BinarySerializer 8

end BtcLean.Impl.ISA.X86.Wire
