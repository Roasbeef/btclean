import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.PayToHashConcat
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # What btcd's abstractVerify needs on x86-64
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages

/-- The linked code of abstractVerify and its callees, and the contracts of the
runtime. -/
structure VerifyNeeds (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- nipN and the conversion of an error. -/
  stack : StackNeeds p lib H d I start
  /-- The code of abstractVerify. -/
  code : Linked p I start (btcdAMD64AbstractVerifyBase, btcdAMD64AbstractVerify)
  /-- The code of PopBool. -/
  pop : Linked p I start (btcdAMD64PopBoolBase, btcdAMD64PopBool)
  /-- The code that joins two strings. -/
  join : Linked p I start (btcdAMD64ConcatString2Base, btcdAMD64ConcatString2)
  /-- The library serves it. -/
  joins : PayToHash.Concats p lib H d
  /-- The second part of the message can be read. -/
  suffix : Span p.readable btcdAMD64VerifyFailedBase 7

end BtcLean.Impl.ISA.X86
