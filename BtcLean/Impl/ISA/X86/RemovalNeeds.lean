import BtcLean.Impl.ISA.X86.DeletionNeeds
import BtcLean.Impl.ISA.X86.PushNeeds

/-!
  # The callees of removeSignature on x86-64

  The routine calls pushEncoding and FindAndDelete.

  Checked claims:
  * The runtime calls of FindAndDelete include those of pushEncoding.
-/

namespace BtcLean.Impl.ISA.X86.Removal

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code and the runtime calls that the routine needs. The two callees
have `depth` bytes of stack below their frames. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The routine itself. -/
  code : Linked p I start (btcdAMD64RemoveSignatureBase, btcdAMD64RemoveSignature)
  /-- The code of pushEncoding. -/
  build : Linked p I start (btcdAMD64PushEncodingBase, btcdAMD64PushEncoding)
  /-- FindAndDelete and its callees. -/
  delete : Deletion.Needs p lib H depth I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth : Nat} {I : Word → Prop}
  {start : Memory}

/-- What pushEncoding needs. -/
theorem Needs.push (h : Needs p lib H depth I start) : Push.Needs p lib H depth I start where
  user := h.delete.user
  code := h.build
  move := h.delete.move
  make := h.delete.make
  type := h.delete.type
  copies := h.delete.copies
  slices := h.delete.slices

end BtcLean.Impl.ISA.X86.Removal
