import BtcLean.Impl.ISA.RV64.VerifyKeyHashReject

/-!
  # RV64 Core caller after a mismatching key hash

  The comparison chooses a permitted result on the actual two
  operands. The stack still contains the original signature and
  key when the verifier releases both payloads and their array.

  Checked claims:
  * A reached verifier return restores the caller and reports zero and error 11.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV (State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live regs)
open Tokenizer (Keeps)

variable {sig hash signature key : List UInt8}

set_option maxRecDepth 65536

/-- A failed comparison returns through the interpreter and verifier
after the linked releases, with the measured caller result. -/
def MismatchExit (hash signature key : List UInt8) (out : State) : Prop :=
  ∃ ptr address array s t stop start back,
    Decided hash signature key ptr address array s t ∧ EqualFailure hash t stop ∧
    CheckedTrace permissions stop start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
    Verify.StackDeleted permissions live respond coreRV64VerifyScriptBase sp array 4
      [(ptr, signature), (address, key)] start back ∧
    Returns permissions back (· = out) ∧
    out.pc = 0x6200 ∧ GetOp.Restored regs out.regs ∧ out.regs 10 = 0 ∧
    (readLE out.mem 0x4000 4).truncate 32 = 11 ∧ Keeps live stop.mem out.mem

/-- An admitted comparison and scratch assignment reaches the
public caller with result zero and status EQUALVERIFY. -/
theorem Rejects.witness (run : Rejects sig hash signature key false) :
    ∃ out, MismatchExit hash signature key out ∧
      out.pc = 0x6200 ∧ GetOp.Restored regs out.regs ∧ out.regs 10 = 0 ∧
      (readLE out.mem 0x4000 4).truncate 32 = 11 := by
  obtain ⟨ptr, address, array, _, x, _, init⟩ := run
  obtain ⟨z, _, next⟩ := init x.mem
  obtain ⟨_, _, u, _, written⟩ := next z.mem
  obtain ⟨v, _, finish⟩ := written u.mem
  obtain ⟨_, _, _, _, _, _, ⟨reply, ok⟩, rest⟩ := finish v.mem
  obtain ⟨s, _, t, stop, decision, failure, start, back, path, entry, deleted, before, out,
    trace, dec, last, pc, restored, result, status, kept⟩ := rest reply ok
  exact ⟨out, ⟨ptr, address, array, s, t, stop, start, back, decision, failure,
    path, entry, deleted, ⟨before, out, trace, dec, last, rfl⟩, pc, restored, result, status,
    kept⟩, pc, restored, result, status⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
