import BtcLean.Impl.ISA.RV64.VerifyBackupRemoved
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPrepareBoolean
import BtcLean.Impl.ISA.RV64.VerifyVectorBooleanDecision

/-!
  # Taking the EQUALVERIFY branch above an empty key

  Checked claims:
  * Dropping both nonempty operands retains both lower slots and tests the comparison bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp)
open Verify
open BtcLean.Script (Flags)
open KeyHash (EmptyHistory VectorCompared PairRemoved VectorAfterPair Decided)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature : Script.Token}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- After removing the operands, the same live frame still describes
the earlier caller and the saved copy, for either comparison result. -/
theorem removeZeroKey
    (seen : VectorCompared hash right [] (firstPtr right) 0 (headers 4) result
      (lockingFrame flags s w))
    (size : hash.length = 20) :
    ∃ u, PairRemoved (headers 4) result u ∧
      VectorAfterPair hash right [] (firstPtr right) 0 (headers 4) u (lockingFrame flags s w) := by
  obtain ⟨u, run⟩ := seen.remove size
  have frame : Framed result.mem u.mem (sp + 64) 8 :=
    run.2.2.2.2.symm ▸ KeyHash.poppedFrame
  exact ⟨u, run, run.afterVectors seen fun _ prior =>
    ⟨prior.1, prior.2.trans (LockKept.stackEnd frame)⟩⟩

/-- The digest history supplies the free Boolean storage. Every comparison
result reaches the branch that tests the published Boolean. -/
theorem decidePairZeroKey
    (seen : VectorCompared hash right [] (firstPtr right) 0 (headers 4) result
      (lockingFrame flags s w))
    (origin : EmptyHistory sig hash right [] (firstPtr right) 0 (headers 4) 0 out)
    (size : hash.length = 20) (kb : right.length ≤ 520) :
    ∃ u v, PairRemoved (headers 4) result u ∧
      VectorAfterPair hash right [] (firstPtr right) 0 (headers 4) u (lockingFrame flags s w) ∧
      Decided hash right [] (firstPtr right) 0 (headers 4) u v := by
  obtain ⟨u, deleted, pair⟩ := removeZeroKey seen size
  obtain ⟨_, prepared⟩ := pair.prepareEmptyFrom origin size kb (by decide)
  obtain ⟨_, filled⟩ := prepared.vectorFill pair size
  obtain ⟨v, branch⟩ := filled.vectorBranch pair size
  exact ⟨u, v, deleted, pair, branch⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
