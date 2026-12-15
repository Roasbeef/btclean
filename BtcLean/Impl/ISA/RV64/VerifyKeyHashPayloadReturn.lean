import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadCopy

/-!
  # The RV64 signature builder return

  Both payload paths share the same guard check, nine saved words
  and return to the signature helper.

  Checked claims:
  * The builder restores the caller state and returns its destination.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

/-- The actual epilogue checks its canary, restores all saved
registers and returns the script object to the incoming link. -/
theorem returnPayload
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (regs : BuilderBase r q) (saved : BuilderSaved r m)
    (top : r 2 = checkFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64BuildSignatureScriptBase + 176, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = pushObject ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size) :=
    Need.some.mpr ex
  obtain ⟨link, s0, s1, s2, s3, s4, s5, s6, s7, stored⟩ := saved
  obtain ⟨stack, obj, canary, high⟩ := regs
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, canary]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [stored, guard, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 9 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4, s5, s6, s7]
  exact ⟨rfl, ⟨rfl, top.symm, high 3 (by decide), high 4 (by decide),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, high 24 (by decide), high 25 (by decide),
    high 26 (by decide), high 27 (by decide)⟩, obj, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
