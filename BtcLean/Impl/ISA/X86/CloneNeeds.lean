import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.GoSlices

/-!
  # The callees of shallowCopyTx on x86-64

  The routine calls runtime.makeslice four times, once for each element type
  of the copy.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code, the constants and the runtime calls that the routine needs. The
runtime calls have `depth` bytes of stack below their frames. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The addresses are canonical. -/
  user : Canonical p
  /-- The routine itself. -/
  code : Linked p I start (btcdAMD64ShallowCopyTxBase, btcdAMD64ShallowCopyTx)
  /-- The allocation of a slice. -/
  make : Linked p I start (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice)
  /-- The descriptors of the element types. -/
  types : ∀ k ∈ [GoElement.inputPointer, .outputPointer, .input, .output],
    Constant p I start (k.base, k.image)
  /-- The write barrier flag. -/
  flag : Opcodes p I start
  /-- The runtime allocates slices. -/
  slices : Slices p lib H depth

end BtcLean.Impl.ISA.X86.Clone
