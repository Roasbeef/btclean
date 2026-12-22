import BtcLean.Impl.ISA.RV64.VerifyBackupRemoved
import BtcLean.Impl.ISA.RV64.VerifyNullCompare
import BtcLean.Impl.ISA.RV64.VerifyVectorBooleanDecision

/-!
  # Taking the EQUALVERIFY branch above an empty signature

  Checked claims:
  * Dropping both nonempty operands retains both lower slots and tests the comparison bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp)
open Verify
open BtcLean.Script (Flags)
open KeyHash (VectorHandlerHistory VectorCompared PairRemoved VectorAfterPair Decided)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

/-- After removing the operands, the same live frame still describes
the earlier caller and the saved copy, for either comparison result. -/
theorem removeNull
    (seen : VectorCompared hash [] right 0 (payload 1) array result (lockingFrame flags s w))
    (size : hash.length = 20) :
    ∃ u, PairRemoved array result u ∧
      VectorAfterPair hash [] right 0 (payload 1) array u (lockingFrame flags s w) := by
  obtain ⟨u, run⟩ := seen.remove size
  have frame : Framed result.mem u.mem (sp + 64) 8 :=
    run.2.2.2.2.symm ▸ KeyHash.poppedFrame
  exact ⟨u, run, run.afterVectors seen fun _ prior =>
    ⟨prior.1, prior.2.trans (LockKept.stackEnd frame)⟩⟩

/-- The digest history supplies the free Boolean storage. Every comparison
result reaches the branch that tests the published Boolean. -/
theorem decidePairNull
    (seen : VectorCompared hash [] right 0 (payload 1) array result (lockingFrame flags s w))
    (origin : VectorHandlerHistory sig hash [] right 0 (payload 1) array fresh out)
    (size : hash.length = 20) (kb : right.length ≤ 520) :
    ∃ u v, PairRemoved array result u ∧
      VectorAfterPair hash [] right 0 (payload 1) array u (lockingFrame flags s w) ∧
      Decided hash [] right 0 (payload 1) array u v := by
  obtain ⟨u, deleted, pair⟩ := removeNull seen size
  obtain ⟨_, prepared⟩ := pair.prepareFrom origin size (by decide) kb
  obtain ⟨_, filled⟩ := prepared.vectorFill pair size
  obtain ⟨v, branch⟩ := filled.vectorBranch pair size
  exact ⟨u, v, deleted, pair, branch⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
