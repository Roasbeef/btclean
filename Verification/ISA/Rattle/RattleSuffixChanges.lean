import RattleSuffixDispatch
import RattleTruncatedChanges

/-!
  # Reversing the branch after EvalScript

  VerifyScript tests AL at +331. Decode and execute the test and the
  branch again after changing the condition byte at +334.

  Checked claims:
  * Both decoders distinguish the new condition from the original one.
  * With AL zero, the linked branch reaches +736. The changed branch
    falls through to +339 under its own decoding.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle.FullSuffix

open BtcLean.Impl.Btcd.RiscV (Word)
open SpendImages (coreAMD64VerifyScriptBase)

set_option maxRecDepth 65536

private def nextPC (code : Array Byte) : Option Word := do
  let (test, n) ← decodeAt code 331
  let (jump, k) ← decodeAt code (331 + n)
  guard (n == 2 && k == 6 && rowOK code 331 n test && rowOK code (331 + n) k jump)
  let s : State := ⟨coreAMD64VerifyScriptBase + 331, fun _ => 0, .unknown, fun _ => 0, 0⟩
  let t ← execute test n s
  return (← execute jump k t).pc

/-- Both Rattle decoders accept the reversed branch under its new
description. When EvalScript returns zero, btclean takes the original
branch to +736 and falls through to +339 on the changed bytes. -/
theorem reversed_branch :
    verifyChange 333 334 0x85 = true ∧
    nextPC Verify.part = some (coreAMD64VerifyScriptBase + 736) ∧
    nextPC (Verify.part.set! 334 0x85) = some (coreAMD64VerifyScriptBase + 339) := by
  decide +kernel

#assert_axioms reversed_branch

end BtcLean.Impl.ISA.X86.Rattle.FullSuffix
