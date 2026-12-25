import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.X86.DigestBlocks

/-!
  # The code of btcd's OP_SHA256 and OP_HASH256 on x86-64

  Checked claims:
  * Both functions have the shape of a hash opcode with an array of 32 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start : Memory}

/-- OP_SHA256 copies its digest to the array. -/
theorem sha256_copy (code : Linked p I start (btcdAMD64OpSha256Base, btcdAMD64OpSha256))
    (user : Canonical p) : CopyStep p H I start btcdAMD64OpSha256Base 168 32 133 208 := by
  x86_digest_copy
  go_step text run []
  x86_digest_move 16 (ArrayCopy.inner (a := 0) (b := 96) (wide := 32) (L := ⟨168, 40⟩) user h
    (BitVec.add_zero sp).symm (by decide) (by decide) (by decide) (of_decide_eq_true rfl))
  go_step text run []
  x86_digest_move 16 (ArrayCopy.inner (a := 96) (b := 64) (wide := 32) (L := ⟨168, 40⟩) user h rfl
    (by decide) (by decide) (by decide) (of_decide_eq_true rfl))
  go_step text run [known% h 152 8 obj]
  refine ⟨h.get user 152 8 (by decide), ?_⟩
  x86_digest_move 16 (ArrayCopy.outer (a := 64) (L := ⟨168, 40⟩) user h rfl (by decide) own free)
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
    found, own, rfl⟩

/-- OP_SHA256 pushes the array. -/
theorem sha256_push (code : Linked p I start (btcdAMD64OpSha256Base, btcdAMD64OpSha256))
    (user : Canonical p) : PushStep p H I start btcdAMD64OpSha256Base 168 32 208 := by
  x86_digest_push 168 160 208 btcdAMD64OpSha256Base 8667376

/-- OP_SHA256 has the shape of a hash opcode. -/
theorem sha256_code (code : Linked p I start (btcdAMD64OpSha256Base, btcdAMD64OpSha256))
    (user : Canonical p) : DigestCode p H I start btcdAMD64OpSha256Base
      btcdAMD64Bytes32TypeBase btcdAMD64Sha256Base 168 32 50 95 133 208 := by
  refine ⟨?_, ?_, ?_, ?_, sha256_copy code user, sha256_push code user, by decide⟩
  · x86_digest_opens (go_deep user code h text run 168 160 40 [(168, 8, link)]) 208
  · x86_digest_bad 168 160
  · x86_digest_save 144 136 128 btcdAMD64Bytes32TypeBase
  · x86_digest_ask 152 144 136 128

/-- OP_HASH256 copies its digest to the array. -/
theorem hash256_copy (code : Linked p I start (btcdAMD64OpHash256Base, btcdAMD64OpHash256))
    (user : Canonical p) : CopyStep p H I start btcdAMD64OpHash256Base 168 32 133 208 := by
  x86_digest_copy
  go_step text run []
  x86_digest_move 16 (ArrayCopy.inner (a := 0) (b := 96) (wide := 32) (L := ⟨168, 40⟩) user h
    (BitVec.add_zero sp).symm (by decide) (by decide) (by decide) (of_decide_eq_true rfl))
  go_step text run []
  x86_digest_move 16 (ArrayCopy.inner (a := 96) (b := 64) (wide := 32) (L := ⟨168, 40⟩) user h rfl
    (by decide) (by decide) (by decide) (of_decide_eq_true rfl))
  go_step text run [known% h 152 8 obj]
  refine ⟨h.get user 152 8 (by decide), ?_⟩
  x86_digest_move 16 (ArrayCopy.outer (a := 64) (L := ⟨168, 40⟩) user h rfl (by decide) own free)
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
    found, own, rfl⟩

/-- OP_HASH256 pushes the array. -/
theorem hash256_push (code : Linked p I start (btcdAMD64OpHash256Base, btcdAMD64OpHash256))
    (user : Canonical p) : PushStep p H I start btcdAMD64OpHash256Base 168 32 208 := by
  x86_digest_push 168 160 208 btcdAMD64OpHash256Base 8666480

/-- OP_HASH256 has the shape of a hash opcode. -/
theorem hash256_code (code : Linked p I start (btcdAMD64OpHash256Base, btcdAMD64OpHash256))
    (user : Canonical p) : DigestCode p H I start btcdAMD64OpHash256Base
      btcdAMD64Bytes32TypeBase btcdAMD64DoubleHashHBase 168 32 50 95 133 208 := by
  refine ⟨?_, ?_, ?_, ?_, hash256_copy code user, hash256_push code user, by decide⟩
  · x86_digest_opens (go_deep user code h text run 168 160 40 [(168, 8, link)]) 208
  · x86_digest_bad 168 160
  · x86_digest_save 144 136 128 btcdAMD64Bytes32TypeBase
  · x86_digest_ask 152 144 136 128

end BtcLean.Impl.ISA.X86.Digest
