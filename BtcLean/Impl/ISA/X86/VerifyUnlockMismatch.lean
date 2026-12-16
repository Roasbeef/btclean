import BtcLean.Impl.ISA.X86.VerifyUnlockReject
import BtcLean.Impl.ISA.X86.VerifyUnlockSigReach

/-!
  # x86-64 Core caller after a mismatching key hash

  The comparison chooses a permitted result on the actual two
  operands. The stack still contains the original signature and
  key when the verifier releases both payloads and their array.

  Checked claims:
  * A reached verifier return restores the caller and reports zero and error 11.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp)
open BtcLean.Impl.ISA.TokenizerImages

variable {sig hash signature key : List UInt8}

set_option maxRecDepth 65536

/-- A failed comparison returns through the interpreter and verifier
after the linked releases, with the measured caller result. -/
def MismatchExit (hash signature key : List UInt8) (out : State) : Prop :=
  ∃ array ptr address target u t stop start back,
    BooleanResult hash signature key array ptr address target u t ∧
    EqualFailure array ptr address signature key t stop ∧
    CheckedTrace permissions stop start ∧ start.pc = coreAMD64VerifyScriptBase + 750 ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4
      [(ptr, signature), (address, key)] start back ∧
    Returns permissions back (· = out) ∧
    Decided registers live stop.mem sp 0x6000 0x5000 11 false out

/-- An admitted comparison and scratch assignment reaches the
public caller with result zero and status EQUALVERIFY. -/
theorem Rejects.witness (run : Rejects sig hash signature key false) :
    ∃ out, MismatchExit hash signature key out ∧
      out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
      out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 11 := by
  obtain ⟨array, ptr, address, _, target, u, t, stop, decision, failure, start, back, path,
    entry, deleted, before, out, trace, dec, last, result⟩ := ComparedThrough.witness run
  exact ⟨out, ⟨array, ptr, address, target, u, t, stop, start, back, decision, failure,
    path, entry, deleted, ⟨before, out, trace, dec, last, rfl⟩, result⟩, result.1,
    result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2.1 (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
