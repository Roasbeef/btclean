import RattleSignatureReceiver

/-!
  # Decoder controls for the linked signature reader

  Each control changes one byte while retaining the original operation
  and interval. The check must fail for each tested dialect separately.

  Checked claims:
  * Both decoders reject changed tag data, address registers, branch
    conditions and displacements as matches for the original operations.
  * A sign-extending move or changed SIB scale fails the same check.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.SpendImages

/-- Both dialects accept the original row and reject the modified
bytes as a match for the original instruction. -/
def changedRowRejected (off pos : Nat) (v : Byte) : Bool :=
  let code := btcdAMD64CheckSignatureEncoding
  (decodeAt code off).any fun (op, n) =>
    let changed := code.set! pos v
    rowOK code off n op &&
      !covers spendOK changed intel off (off + n) op &&
      !covers spendOK changed amd off (off + n) op

/-- Changing just the tag immediate, base register, JNE condition or
jump displacement breaks both matches to the linked operation. -/
theorem tag_changes_rejected :
    changedRowRejected 74 76 0x31 = true ∧ changedRowRejected 74 75 0x3a = true ∧
    changedRowRejected 77 78 0x84 = true ∧ changedRowRejected 77 79 0x0f = true := by
  decide +kernel

/-- Changing MOVZX to MOVSX, its byte offset or the later indexed
operand's scale breaks both matches to the linked operation. -/
theorem load_changes_rejected :
    changedRowRejected 83 84 0xbe = true ∧ changedRowRejected 83 86 0x02 = true ∧
    changedRowRejected 137 141 0x5e = true := by
  decide +kernel

#assert_axioms tag_changes_rejected
#assert_axioms load_changes_rejected

end BtcLean.Impl.ISA.X86.Rattle
