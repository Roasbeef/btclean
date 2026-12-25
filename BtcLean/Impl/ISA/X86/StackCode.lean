import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # The code of btcd's stack methods on x86-64
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The linked methods that the dispatcher calls, and what they need. -/
structure MethodCode (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- nipN and the runtime. -/
  needs : StackNeeds p lib H d I start
  /-- DropN. -/
  drop : Linked p I start (btcdAMD64DropNBase, btcdAMD64DropN)
  /-- DupN. -/
  dup : Linked p I start (btcdAMD64DupNBase, btcdAMD64DupN)
  /-- OverN. -/
  over : Linked p I start (btcdAMD64OverNBase, btcdAMD64OverN)
  /-- RotN. -/
  rot : Linked p I start (btcdAMD64RotNBase, btcdAMD64RotN)
  /-- SwapN. -/
  swap : Linked p I start (btcdAMD64SwapNBase, btcdAMD64SwapN)
  /-- Tuck. -/
  tuck : Linked p I start (btcdAMD64TuckBase, btcdAMD64Tuck)

end BtcLean.Impl.ISA.X86
