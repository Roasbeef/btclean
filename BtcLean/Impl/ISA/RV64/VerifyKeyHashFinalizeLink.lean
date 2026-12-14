import BtcLean.Impl.ISA.RV64.VerifyKeyHashWrite

/-!
  # The RV64 capacity check before SHA-256 Finalize

  The interpreter reloads the digest vector after Write. It
  takes the ordinary branch when its endpoints differ by 20.

  Checked claims:
  * The call selects the initialized receiver and the 32-byte output.
  * The interpreter saves the eventual hash destination in x25.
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

/-- SHA-256 writes its result into this interpreter temporary. -/
def intermediate : Word := child sp + 1560

/-- After reloading the digest header, the checked caller takes
the exact-size branch and passes both addresses to Finalize. -/
theorem finalizeLink (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (exec : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (saved : r 8 = receiver)
    (result : Core.Output.Header m (child sp + 816) (reader 20)
      (reader 20 + 20) (reader 20 + 20)) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 13016, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256FinalizeBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13042 ∧
      t.regs 10 = receiver ∧ t.regs 11 = intermediate ∧
      t.regs 20 = intermediate ∧ t.regs 25 = reader 20 ∧
      (∀ j, j ∉ [1, 10, 11, 15, 20, 25] → t.regs j = r j) ∧ t.mem = m) := by
  rv_window mapped exec
  rw [top]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [show child sp + 824 = child sp + 816 + 8 from rfl, result.1, result.2.1,
    ite_eq_right (by decide)]
  rv_window mapped exec
  rw [top, saved]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
