import BtcLean.Impl.ISA.RV64.VerifyBackupDecisionThrough
import BtcLean.Impl.ISA.RV64.VerifyNullRemoved

/-!
  # The equality decision for every permitted reply

  Checked claims:
  * All scratch and comparison choices reach a decision with the original caller and saved key.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (VectorCompared PairRemoved VectorAfterPair Decided VectorAtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

/-- A continuation receives the exact digest, its publication state,
the two-item stack and the branch state on each path. -/
def NullDecisionThroughAt (flags : Flags) (sig hash : List UInt8) (key : Script.Token)
    (array fresh : Word) (s t : State)
    (next : State → State → State → State → Prop) : Prop :=
  NullDigestThrough flags sig hash key array fresh t (fun out =>
    ∃ w z call, NullCommitted flags hash key.data array fresh s t out w z ∧
      CheckedTrace permissions z call ∧
      VectorAtCompare hash [] key.data 0 (payload 1) array call (lockingFrame flags s w) ∧
      (∃ reply, Memcmp.Reply 20 call reply) ∧
      ∀ reply, Memcmp.Reply 20 call reply →
        CheckedArrives permissions reply (fun result =>
          VectorCompared hash [] key.data 0 (payload 1) array result (lockingFrame flags s w) ∧
          ∃ u v, PairRemoved array result u ∧
            VectorAfterPair hash [] key.data 0 (payload 1) array u (lockingFrame flags s w) ∧
            Decided hash [] key.data 0 (payload 1) array u v ∧ next out w u v))

/-- The locking path reaches the Boolean branch under all four
hash method choices and every permitted response to the comparison. -/
def NullDecisionThrough (flags : Flags) (sig hash : List UInt8) (key : Script.Token)
    (array fresh : Word) (s t : State) (next : State → State → Prop) : Prop :=
  NullDecisionThroughAt flags sig hash key array fresh s t
    (fun _ _ u v => next u v)

/-- Both comparison results consume the committed operands and test
the resulting stack item under the actual verifier flags. -/
theorem NullHashEntry.decision (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20) :
    NullDecisionThrough flags sig hash key array fresh s t (fun _ _ => True) := by
  unfold NullDecisionThrough NullDecisionThroughAt
  apply (h.compare seq size).extend
  rintro out done _ _ ⟨w, z, call, push, trace, request, possible, every⟩
  refine ⟨w, z, call, push, trace, request, possible, ?_⟩
  intro reply answer
  obtain ⟨result, path, seen⟩ := every reply answer
  obtain ⟨u, v, deleted, pair, branch⟩ := decidePairNull seen (h.history size done) size
    seq.bounds.2
  exact ⟨result, path, seen, u, v, deleted, pair, branch, trivial⟩

/-- A continuation keeps the original publication when it uses
the caller's saved fields after the comparison. -/
theorem NullDecisionThroughAt.extend {before after : State → State → State → State → Prop}
    (path : NullDecisionThroughAt flags sig hash key array fresh s t before)
    (step : ∀ out w u v,
      NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out →
      NullPublished flags hash key.data array fresh s t out w →
      VectorAfterPair hash [] key.data 0 (payload 1) array u (lockingFrame flags s w) →
      Decided hash [] key.data 0 (payload 1) array u v →
      before out w u v → after out w u v) :
    NullDecisionThroughAt flags sig hash key array fresh s t after := by
  apply NullDigestThrough.extend path
  rintro out done _ _ ⟨w, z, call, push, trace, request, possible, every⟩
  refine ⟨w, z, call, push, trace, request, possible, ?_⟩
  intro reply answer
  obtain ⟨result, reached, seen, u, v, deleted, pair, branch, prior⟩ := every reply answer
  exact ⟨result, reached, seen, u, v, deleted, pair, branch,
    step out w u v done push.published pair branch prior⟩

/-- A continuation can consume the published digest, the two
remaining operands and the branch state without choosing a new path. -/
theorem NullDecisionThrough.extend {before after : State → State → Prop}
    (path : NullDecisionThrough flags sig hash key array fresh s t before)
    (step : ∀ out w u v,
      NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out →
      NullPublished flags hash key.data array fresh s t out w →
      VectorAfterPair hash [] key.data 0 (payload 1) array u (lockingFrame flags s w) →
      Decided hash [] key.data 0 (payload 1) array u v →
      before u v → after u v) :
    NullDecisionThrough flags sig hash key array fresh s t after := by
  exact NullDecisionThroughAt.extend (before := fun _ _ => before) (after := fun _ _ => after)
    path step

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
