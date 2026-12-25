import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.MethodNeeds
import BtcLean.Impl.ISA.StackImages

/-!
  # What OP_EQUAL uses on RV64

  This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.SpendImages

/-- The code and the library calls of OP_EQUAL. -/
structure EqualNeeds (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- nipN and the conversion of an error. -/
  stack : StackNeeds p lib H I start
  /-- The code of the function. -/
  code : Linked p I start (btcdRV64OpcodeEqualBase, btcdRV64OpcodeEqual)
  /-- The trampoline to the comparison of two memory ranges. -/
  equalJump : Linked p I start (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
  /-- The comparison. -/
  equal : Linked p I start (btcdRV64MemEqualBase, btcdRV64MemEqual)
  /-- The processor flag for its vector instructions is off. -/
  flag : p.readable vectorFlag ∧ I vectorFlag ∧ start vectorFlag = 0
  /-- The trampoline to the allocator of a small object. -/
  makeJump : Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)
  /-- The allocator. -/
  make : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject)
  /-- The descriptor of a byte. -/
  type : Constant p I start (GoType.one.base, GoType.one.image)
  /-- The library allocates. -/
  makes : GoType.Makes p lib H d

end BtcLean.Impl.ISA.RV64.Method
