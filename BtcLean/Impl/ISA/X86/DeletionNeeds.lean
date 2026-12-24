import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoSlices

/-!
  # The callees of FindAndDelete on x86-64

  The routine calls scriptOpEnd, makeslice, memmove and memequal.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code, the constants and the runtime calls that the routine needs with
`depth` bytes of stack below its frame. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The addresses are canonical. -/
  user : Canonical p
  /-- The routine itself. -/
  code : Linked p I start (btcdAMD64FindAndDeleteBase, btcdAMD64FindAndDelete)
  /-- The opcode reader. -/
  next : Linked p I start (btcdAMD64ScriptOpEndBase, btcdAMD64ScriptOpEnd)
  /-- The byte move. -/
  move : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)
  /-- The allocation of a slice. -/
  make : Linked p I start (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice)
  /-- The comparison. -/
  equal : Linked p I start (btcdAMD64MemEqualBase, btcdAMD64MemEqual)
  /-- The loops of the comparison. -/
  body : Linked p I start (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody)
  /-- The descriptor of the byte type. -/
  type : Constant p I start (GoElement.byte.base, GoElement.byte.image)
  /-- The runtime moves bytes. -/
  copies : Copies p lib H
  /-- The runtime compares bytes. -/
  compares : Compares p lib H
  /-- The runtime allocates slices. -/
  slices : ∃ d, 8 + d ≤ depth ∧ Slices p lib H d
  /-- The opcode reader has enough stack. -/
  deep : 16 ≤ depth

end BtcLean.Impl.ISA.X86.Deletion
