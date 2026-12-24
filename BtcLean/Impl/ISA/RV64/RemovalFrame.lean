import BtcLean.Impl.ISA.RV64.RemovalCall

/-!
  # The permissions of one RV64 removeSignature call

  These facts do not depend on the memory. The stack area covers the frames of
  both callees.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The facts of one call that do not depend on the memory. -/
structure Frame (p : Permissions) (H : GoHeap) (c : Call) (size width : Nat) : Prop where
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The frame is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The stack area is available. -/
  held : c.area.Held p H
  /-- The stack bound is aligned. -/
  guard : (c.thread + 16).toNat % 8 = 0
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- The script length is in the range of the byte routines. -/
  small : size < 2 ^ 31
  /-- The signature is within the element limit. -/
  limit : width ≤ 520
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size

end BtcLean.Impl.ISA.RV64.Removal
