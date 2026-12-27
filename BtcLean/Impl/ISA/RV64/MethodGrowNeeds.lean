import BtcLean.Impl.ISA.RV64.GrowRows
import BtcLean.Impl.ISA.RV64.MethodNeeds

/-!
  # What a stack method needs to move its table on RV64

  If the table is full, the method calls growslice. So the proof needs the code
  of growslice, the descriptor of a slice and the contract of the library.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code and the contract behind growslice. The call gets `d` bytes of the stack. -/
structure GrowNeeds (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The write barrier is off. -/
  quiet : Quiet p I start
  /-- The jump to growslice. -/
  jump : Linked p I start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline)
  /-- The code of growslice. -/
  body : Linked p I start (btcdRV64GrowSliceBase, btcdRV64GrowSlice)
  /-- The descriptor of a slice. -/
  type : Constant p I start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType)
  /-- The library makes a longer table. -/
  grows : GrowsRows p lib H d

end BtcLean.Impl.ISA.RV64.Method
