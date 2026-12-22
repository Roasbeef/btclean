import RattleEmptySelected

/-!
  # Decoder controls for the 68-cycle empty signature path

  Checked claims:
  * Every instruction boundary comes from decoding the original linked bytes.
  * Changing the barrier immediate reverses the branch on a zero word.
  * Both Rattle configurations distinguish a changed byte in each of the 68 instructions.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- Change the last byte of an instruction or one of its first two
bytes. A NOP may ignore a changed displacement or prefix. Both configurations
must accept the original and reject the modified row as a match. -/
def changedInterval (code : Array Byte) (off n : Nat) (op : Instruction) : Bool :=
  let different := fun pos =>
    let changed := code.set! pos (code[pos]! ^^^ 1)
    !covers spendOK changed intel off (off + n) op &&
      !covers spendOK changed amd off (off + n) op
  rowOK code off n op &&
    (different (off + n - 1) || different off || (n > 1 && different (off + 1)))

/-- Run one byte control for each decoded instruction. The count
must land exactly at the supplied end or the check fails. -/
def checkIntervals (code : Array Byte) (stop : Nat) (off : Nat) : Nat → Bool
  | 0 => off == stop
  | count + 1 =>
    (decodeAt code off).any fun (op, n) =>
      0 < n && off + n ≤ stop && changedInterval code off n op &&
        checkIntervals code stop (off + n) count

/-- All sixteen guard and spill instructions and the five instructions
that reload the key and call its checker reject altered bytes. -/
theorem empty_call_changes :
    checkIntervals btcdAMD64OpcodeCheckSig 182 113 12 = true ∧
    checkIntervals btcdAMD64OpcodeCheckSig 461 442 4 = true ∧
    checkIntervals btcdAMD64OpcodeCheckSig 2775 2743 5 = true := by
  decide +kernel

/-- The sixteen key checker instructions reject altered bytes on the
branch with the two policy bits clear. -/
theorem key_guard_changes :
    checkIntervals btcdAMD64CheckPubKeyEncoding 31 0 9 = true ∧
    checkIntervals btcdAMD64CheckPubKeyEncoding 57 51 2 = true ∧
    checkIntervals btcdAMD64CheckPubKeyEncoding 262 252 5 = true := by
  decide +kernel

/-- All 25 instructions from the nil test through the handler's RET
reject altered bytes, including the RIP-relative barrier comparison. -/
theorem empty_store_changes :
    checkIntervals btcdAMD64OpcodeCheckSig 2832 2775 12 = true ∧
    checkIntervals btcdAMD64OpcodeCheckSig 2941 2903 6 = true ∧
    checkIntervals btcdAMD64OpcodeCheckSig 2977 2954 7 = true := by
  decide +kernel

/-- Both enclosing three-instruction epilogues reject altered bytes. -/
theorem empty_step_changes :
    checkIntervals btcdAMD64DispatchOpcode 2549 2543 3 = true ∧
    checkIntervals btcdAMD64ExecuteOpcode 630 624 3 = true := by
  decide +kernel

private def barrierOne :=
  btcdAMD64OpcodeCheckSig.set! 2938 1

private def barrierNext (code : Array Byte) : Option Word := do
  let (cmp, n) ← decodeAt code 2932
  let (branch, m) ← decodeAt code (2932 + n)
  guard (n == 7 && m == 2 && rowOK code 2932 n cmp && rowOK code (2932 + n) m branch)
  let s : State := {
    pc := btcdAMD64OpcodeCheckSigBase + 2932
    regs := fun _ => 0
    mem := fun _ => 0
    flags := .unknown
    fsBase := 0 }
  let t ← execute cmp n s
  return (← execute branch m t).pc

/-- Both processors accept the changed immediate. With the write
barrier disabled, the original comparison skips the barrier call.
Rebinding to the new instruction instead takes the fallthrough. -/
theorem empty_barrier_control :
    barrierNext btcdAMD64OpcodeCheckSig = some (btcdAMD64OpcodeCheckSigBase + 2954) ∧
    barrierNext barrierOne = some (btcdAMD64OpcodeCheckSigBase + 2941) := by
  decide +kernel

#assert_axioms empty_barrier_control
#assert_axioms empty_call_changes
#assert_axioms key_guard_changes
#assert_axioms empty_store_changes
#assert_axioms empty_step_changes

end BtcLean.Impl.ISA.X86.Rattle
