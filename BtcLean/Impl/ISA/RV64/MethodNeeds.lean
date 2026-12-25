import BtcLean.Impl.ISA.RV64.MethodErrorNeeds

/-!
  # What btcd's stack methods need on RV64

  Every stack method ends in nipN or in a push. nipN calls the runtime to move
  slice records and to allocate a script error. This module collects the linked
  code and the runtime contracts for that, and it contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages

/-- The linked code that removes a stack item, and the contracts of the
runtime. -/
structure StackNeeds (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code of nipN. -/
  nip : Linked p I start (btcdRV64NipNBase, btcdRV64NipN)
  /-- The runtime copies slice records. -/
  slices : SliceCopy.Needs p lib I start
  /-- The routine can return an error. -/
  errors : ErrorNeeds p lib H I start

end BtcLean.Impl.ISA.RV64.Method
