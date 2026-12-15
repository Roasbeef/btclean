import BtcLean.Impl.ISA.RV64.VerifyKeyHashPublishResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReads

/-!
  # Restoring the EvalChecksig caller

  The script is inline even when the signature pattern needed a larger
  buffer. The linked return tests the stored length and guard, then
  restores every nonvolatile register and the interpreter's stack pointer.

  Checked claims:
  * Writing the signature result leaves the saved words intact.
  * Both inline lengths give a successful helper return with no further stores.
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

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

/-- Publishing the result changes no save slot, length word or guard. -/
theorem decisionPreserved (result : Bool) (saved : CheckSaved r m)
    (length : readLE m (checkFrame + 84) 4 = word n)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckSaved r (decisionMemory m result) ∧
    readLE (decisionMemory m result) (checkFrame + 84) 4 = word n ∧
    readLE (decisionMemory m result) 0x6028 8 = 0xc0ffee := by
  simpa (disch := exact away (by decide)) only [CheckSaved, decisionMemory,
    DisjointRead.read_store] using And.intro saved (And.intro length guard)

/-- Both sizes of the inline script code skip deallocation. The helper
checks the guard, restores the caller and returns success at its saved link. -/
theorem returnCheckSig
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (top : r 2 = child sp) (even : r 1 &&& ~~~1 = r 1)
    (one : q 8 = 1) (stack : q 2 = checkFrame) (cell : q 20 = 0x6028)
    (fixed : GlobalRegs r q) (saved : CheckSaved r m)
    (length : readLE m (checkFrame + 84) 4 = word n) (bound : n ≤ 25)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64EvalCheckSigBase + 432, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64EvalCheckSigBase
        coreRV64EvalCheckSig.size) := Need.some.mpr ex
  obtain ⟨link, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, canary⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, length, Tokenizer.extend_small (by omega)]
  refine ⟨access (by decide), ?_⟩
  have fit : (word n).toNat ≤ (28 : Word).toNat := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (28 : Word).toNat = 28 from rfl]
    omega
  rw [ite_eq_right (by simpa only [decide_eq_true_eq] using Nat.not_lt_of_ge fit)]
  rv_block mapped
  rw [stack, cell, canary, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 13 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, one]
  exact ⟨rfl, ⟨rfl, top.symm, fixed.1, fixed.2, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
