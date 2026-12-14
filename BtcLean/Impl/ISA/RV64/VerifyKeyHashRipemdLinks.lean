import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdBody
import BtcLean.Impl.ISA.Core.RipemdFinalize

/-!
  # The two RV64 Core RIPEMD-160 calls

  After Write, a0 still points at the receiver. The caller
  loads the output pointer from s9 and calls Finalize.

  Checked claims:
  * The first call selects the 32-byte digest and the new context.
  * The second call uses the returned reference and the 20-byte buffer.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open Core.SequencePool (reader)

/-- The checked Write call uses the initialized receiver, the
saved temporary and the SHA-256 digest length. -/
theorem ripemdWriteLink (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (saved : r 8 = ripemdReceiver) (src : r 20 = intermediate) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 13052, r, m⟩ (fun t =>
      t.pc = coreRV64Ripemd160WriteBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13064 ∧
      t.regs 10 = ripemdReceiver ∧ t.regs 11 = intermediate ∧ t.regs 12 = 32 ∧
      (∀ j, j ∉ [1, 10, 11, 12] → t.regs j = r j) ∧ t.mem = m) := by
  rv_window mapped ex
  rw [saved, src]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- The checked Finalize call forwards the reference from Write
and loads the address of the actual 20-byte allocation. -/
theorem ripemdFinalizeLink (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (ref : r 10 = ripemdReceiver) (dest : r 25 = reader 20) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 13064, r, m⟩ (fun t =>
      t.pc = coreRV64Ripemd160FinalizeBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13070 ∧
      t.regs 10 = ripemdReceiver ∧ t.regs 11 = reader 20 ∧
      (∀ j, j ∉ [1, 11] → t.regs j = r j) ∧ t.mem = m) := by
  rv_window mapped ex
  rw [dest]
  refine ⟨_, .refl, rfl, rfl, ref, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
