import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.X86.DigestBlocks

/-!
  # The code of btcd's OP_RIPEMD160 and OP_HASH160 on x86-64

  Checked claims:
  * Both functions have the shape of a hash opcode with an array of 20 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start : Memory}

/-- OP_RIPEMD160 copies its digest to the array. -/
theorem ripemd_copy (code : Linked p I start (btcdAMD64OpRipemd160Base, btcdAMD64OpRipemd160))
    (user : Canonical p) : CopyStep p H I start btcdAMD64OpRipemd160Base 104 20 103 129 := by
  x86_digest_copy
  go_step text run [known% h 88 8 obj]
  refine ⟨h.get user 88 8 (by decide), ?_⟩
  x86_digest_move 4 (ArrayCopy.outer (a := 0) (L := ⟨104, 40⟩) user h (BitVec.add_zero sp).symm
    (by decide) own free)
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
    found, own, rfl⟩

/-- OP_RIPEMD160 pushes the array. -/
theorem ripemd_push (code : Linked p I start (btcdAMD64OpRipemd160Base, btcdAMD64OpRipemd160))
    (user : Canonical p) : PushStep p H I start btcdAMD64OpRipemd160Base 104 20 129 := by
  x86_digest_push 104 96 144 btcdAMD64OpRipemd160Base 8668272

/-- OP_RIPEMD160 has the shape of a hash opcode. -/
theorem ripemd_code (code : Linked p I start (btcdAMD64OpRipemd160Base, btcdAMD64OpRipemd160))
    (user : Canonical p) : DigestCode p H I start btcdAMD64OpRipemd160Base
      btcdAMD64DigestTypeBase btcdAMD64Ripemd160Base 104 20 42 78 103 129 := by
  refine ⟨?_, ?_, ?_, ?_, ripemd_copy code user, ripemd_push code user, by decide⟩
  · x86_digest_opens (go_open user code h text run 104 96 [(104, 8, link)]) 144
  · x86_digest_bad 104 96
  · x86_digest_save 80 72 64 btcdAMD64DigestTypeBase
  · x86_digest_ask 88 80 72 64

/-- OP_HASH160 copies its digest to the array. -/
theorem hash160_copy (code : Linked p I start (btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160))
    (user : Canonical p) : CopyStep p H I start btcdAMD64OpcodeHash160Base 104 20 103 129 := by
  x86_digest_copy
  go_step text run [known% h 88 8 obj]
  refine ⟨h.get user 88 8 (by decide), ?_⟩
  x86_digest_move 4 (ArrayCopy.outer (a := 0) (L := ⟨104, 40⟩) user h (BitVec.add_zero sp).symm
    (by decide) own free)
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, h,
    found, own, rfl⟩

/-- OP_HASH160 pushes the array. -/
theorem hash160_push (code : Linked p I start (btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160))
    (user : Canonical p) : PushStep p H I start btcdAMD64OpcodeHash160Base 104 20 129 := by
  x86_digest_push 104 96 144 btcdAMD64OpcodeHash160Base 8666896

/-- OP_HASH160 has the shape of a hash opcode. -/
theorem hash160_code (code : Linked p I start (btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160))
    (user : Canonical p) : DigestCode p H I start btcdAMD64OpcodeHash160Base
      btcdAMD64DigestTypeBase btcdAMD64Hash160Base 104 20 42 78 103 129 := by
  refine ⟨?_, ?_, ?_, ?_, hash160_copy code user, hash160_push code user, by decide⟩
  · x86_digest_opens (go_open user code h text run 104 96 [(104, 8, link)]) 144
  · x86_digest_bad 104 96
  · x86_digest_save 80 72 64 btcdAMD64DigestTypeBase
  · x86_digest_ask 88 80 72 64

end BtcLean.Impl.ISA.X86.Digest
