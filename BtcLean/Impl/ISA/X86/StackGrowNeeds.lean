import BtcLean.Impl.ISA.X86.GrowRows
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # What a stack method needs to move its table on x86-64

  If the table is full, the method calls growslice. So the proof needs the code
  of growslice, the descriptor of a slice and the contract of the library.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code and the contract behind growslice. The call gets `d` bytes of the stack. -/
structure GrowNeeds (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The addresses are canonical. -/
  user : Canonical p
  /-- The write barrier is off. -/
  quiet : Quiet p I start
  /-- The code of growslice. -/
  body : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice)
  /-- The descriptor of a slice. -/
  type : Constant p I start (GoElement.bytes.base, GoElement.bytes.image)
  /-- The library makes a longer table. -/
  grows : GrowsRows p lib H d

end BtcLean.Impl.ISA.X86
