import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodNeeds

/-!
  # The code of btcd's stack methods on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages

/-- The linked methods that the dispatcher calls, and what they need. -/
structure MethodCode (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- nipN and the runtime. -/
  needs : StackNeeds p lib H I start
  /-- DropN. -/
  drop : Linked p I start (btcdRV64DropNBase, btcdRV64DropN)
  /-- DupN. -/
  dup : Linked p I start (btcdRV64DupNBase, btcdRV64DupN)
  /-- OverN. -/
  over : Linked p I start (btcdRV64OverNBase, btcdRV64OverN)
  /-- RotN. -/
  rot : Linked p I start (btcdRV64RotNBase, btcdRV64RotN)
  /-- SwapN. -/
  swap : Linked p I start (btcdRV64SwapNBase, btcdRV64SwapN)
  /-- Tuck. -/
  tuck : Linked p I start (btcdRV64TuckBase, btcdRV64Tuck)

end BtcLean.Impl.ISA.RV64.Method
