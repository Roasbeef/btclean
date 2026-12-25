import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.X86.DigestBlocks

/-!
  # The code of btcd's OP_SHA1 on x86-64

  Checked claims:
  * The function has the shape of a hash opcode with an array of 20 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start : Memory}

/-- OP_SHA1 copies its digest to the array. -/
theorem sha1_copy (code : Linked p I start (btcdAMD64OpSha1Base, btcdAMD64OpSha1))
    (user : Canonical p) : CopyStep p H I start btcdAMD64OpSha1Base 144 20 114 189 := by
  x86_digest_copy
  go_step text run []
  x86_digest_move 4 (ArrayCopy.inner (a := 0) (b := 84) (wide := 20) (L := ⟨144, 40⟩) user h
    (BitVec.add_zero sp).symm (by decide) (by decide) (by decide) (of_decide_eq_true rfl))
  go_step text run []
  x86_digest_move 4 (ArrayCopy.inner (a := 84) (b := 64) (wide := 20) (L := ⟨144, 40⟩) user h rfl
    (by decide) (by decide) (by decide) (of_decide_eq_true rfl))
  go_step text run [known% h 128 8 obj]
  refine ⟨h.get user 128 8 (by decide), ?_⟩
  x86_digest_move 4 (ArrayCopy.outer (a := 64) (L := ⟨144, 40⟩) user h rfl (by decide) own free)
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
    found, own, rfl⟩

/-- OP_SHA1 pushes the array. -/
theorem sha1_push (code : Linked p I start (btcdAMD64OpSha1Base, btcdAMD64OpSha1))
    (user : Canonical p) : PushStep p H I start btcdAMD64OpSha1Base 144 20 189 := by
  x86_digest_push 144 136 184 btcdAMD64OpSha1Base 8667856

/-- OP_SHA1 has the shape of a hash opcode. -/
theorem sha1_code (code : Linked p I start (btcdAMD64OpSha1Base, btcdAMD64OpSha1))
    (user : Canonical p) : DigestCode p H I start btcdAMD64OpSha1Base
      btcdAMD64DigestTypeBase btcdAMD64Sha1SumBase 144 20 50 86 114 189 := by
  refine ⟨?_, ?_, ?_, ?_, sha1_copy code user, sha1_push code user, by decide⟩
  · x86_digest_opens (go_deep user code h text run 144 136 16 [(144, 8, link)]) 184
  · x86_digest_bad 144 136
  · x86_digest_save 120 112 104 btcdAMD64DigestTypeBase
  · x86_digest_ask 128 120 112 104

end BtcLean.Impl.ISA.X86.Digest
