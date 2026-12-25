import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # What OP_EQUAL uses on x86-64

  This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code and the library calls of OP_EQUAL. -/
structure EqualNeeds (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- nipN and the conversion of an error. -/
  stack : StackNeeds p lib H d I start
  /-- The code of the function. -/
  code : Linked p I start (btcdAMD64OpcodeEqualBase, btcdAMD64OpcodeEqual)
  /-- The comparison of two memory ranges. -/
  equal : Linked p I start (btcdAMD64MemEqualBase, btcdAMD64MemEqual)
  /-- Its body. -/
  body : Linked p I start (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody)
  /-- The library compares. -/
  compares : Compares p lib H
  /-- The allocator of a small object. -/
  make : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)
  /-- The descriptor of a byte. -/
  type : Constant p I start (GoType.one.base, GoType.one.image)
  /-- The library allocates. -/
  makes : GoType.Makes p lib H d

end BtcLean.Impl.ISA.X86
