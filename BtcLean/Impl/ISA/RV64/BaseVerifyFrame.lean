import BtcLean.Impl.ISA.RV64.BaseVerifyCall

/-!
  # The permissions of one RV64 base signature check

  These facts about one call of the Verify method do not depend on the memory.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)

/-- The facts of one call that do not depend on the memory. -/
structure Frame (p : Permissions) (H : GoHeap) (S V : Service) (c : Call) (size width : Nat) :
    Prop where
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The frame, the receiver, the engine and the goroutine are aligned. -/
  aligned : c.sp.toNat % 8 = 0 ∧ c.ptr.toNat % 8 = 0 ∧ c.vm.toNat % 8 = 0 ∧
    (c.thread + 16).toNat % 8 = 0
  /-- The stack area is available. -/
  held : (c.area S V).Held p H
  /-- The hash call covers the frames of the earlier steps. -/
  deep : 296 ≤ S.depth
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- The script length is in the range of the byte routines. -/
  small : size < 2 ^ 31
  /-- The signature is within the element limit. -/
  limit : width ≤ 520
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size

end BtcLean.Impl.ISA.RV64.BaseVerify
