import BtcLean.Impl.ISA.RV64.VerifyBackupDecisionThrough
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyRemoved

/-!
  # The equality decision for every permitted reply

  Checked claims:
  * All scratch and comparison choices reach a decision with the original caller and saved pair.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (headers)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (VectorCompared PairRemoved VectorAfterPair Decided VectorAtCompare)

set_option maxRecDepth 65536

variable {op : UInt8}

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature : Script.Token}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- A continuation receives the exact digest, its publication state,
the two-item stack and the branch state on each path. -/
def ZeroKeyDecisionThroughAt (flags : Flags) (sig hash : List UInt8) (signature : Script.Token)
    (s t : State)
    (next : State → State → State → State → Prop) : Prop :=
  ZeroKeyDigestThrough flags sig hash signature t (fun out =>
    ∃ w z call, ZeroKeyCommitted flags hash signature.data s t out w z ∧
      CheckedTrace permissions z call ∧
      VectorAtCompare hash signature.data [] (firstPtr signature.data) 0
        (headers 4) call (lockingFrame flags s w) ∧
      (∃ reply, Memcmp.Reply 20 call reply) ∧
      ∀ reply, Memcmp.Reply 20 call reply →
        CheckedArrives permissions reply (fun result =>
          VectorCompared hash signature.data [] (firstPtr signature.data) 0
            (headers 4) result (lockingFrame flags s w) ∧
          ∃ u v, PairRemoved (headers 4) result u ∧
            VectorAfterPair hash signature.data [] (firstPtr signature.data) 0
              (headers 4) u (lockingFrame flags s w) ∧
            Decided hash signature.data [] (firstPtr signature.data) 0
              (headers 4) u v ∧ next out w u v))

/-- The locking path reaches the Boolean branch under all four
hash method choices and every permitted response to the comparison. -/
def ZeroKeyDecisionThrough (flags : Flags) (sig hash : List UInt8) (signature : Script.Token)
    (s t : State) (next : State → State → Prop) : Prop :=
  ZeroKeyDecisionThroughAt flags sig hash signature s t
    (fun _ _ u v => next u v)

/-- Both comparison results consume the committed operands and test
the resulting stack item under the actual verifier flags. -/
theorem ZeroKeyHashEntry.decision (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ZeroKeyDecisionThrough flags sig hash signature s t (fun _ _ => True) := by
  unfold ZeroKeyDecisionThrough ZeroKeyDecisionThroughAt
  apply (h.compare seq size).extend
  rintro out done _ _ ⟨w, z, call, push, trace, request, possible, every⟩
  refine ⟨w, z, call, push, trace, request, possible, ?_⟩
  intro reply answer
  obtain ⟨result, path, seen⟩ := every reply answer
  obtain ⟨u, v, deleted, pair, branch⟩ := decidePairZeroKey seen (h.history size done) size
    (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1
  exact ⟨result, path, seen, u, v, deleted, pair, branch, trivial⟩

/-- A continuation keeps the original publication when it uses
the caller's saved fields after the comparison. -/
theorem ZeroKeyDecisionThroughAt.extend {before after : State → State → State → State → Prop}
    (path : ZeroKeyDecisionThroughAt flags sig hash signature s t before)
    (step : ∀ out w u v,
      NullDigestReturn flags signature.data [] (firstPtr signature.data) 0 (headers 4) 0 t out →
      ZeroKeyPublished flags hash signature.data s t out w →
      VectorAfterPair hash signature.data [] (firstPtr signature.data) 0
        (headers 4) u (lockingFrame flags s w) →
      Decided hash signature.data [] (firstPtr signature.data) 0 (headers 4) u v →
      before out w u v → after out w u v) :
    ZeroKeyDecisionThroughAt flags sig hash signature s t after := by
  apply ZeroKeyDigestThrough.extend path
  rintro out done _ _ ⟨w, z, call, push, trace, request, possible, every⟩
  refine ⟨w, z, call, push, trace, request, possible, ?_⟩
  intro reply answer
  obtain ⟨result, reached, seen, u, v, deleted, pair, branch, prior⟩ := every reply answer
  exact ⟨result, reached, seen, u, v, deleted, pair, branch,
    step out w u v done push.published pair branch prior⟩

/-- A continuation can consume the published digest, the two
remaining operands and the branch state without choosing a new path. -/
theorem ZeroKeyDecisionThrough.extend {before after : State → State → Prop}
    (path : ZeroKeyDecisionThrough flags sig hash signature s t before)
    (step : ∀ out w u v,
      NullDigestReturn flags signature.data [] (firstPtr signature.data) 0 (headers 4) 0 t out →
      ZeroKeyPublished flags hash signature.data s t out w →
      VectorAfterPair hash signature.data [] (firstPtr signature.data) 0
        (headers 4) u (lockingFrame flags s w) →
      Decided hash signature.data [] (firstPtr signature.data) 0 (headers 4) u v →
      before u v → after u v) :
    ZeroKeyDecisionThrough flags sig hash signature s t after := by
  exact ZeroKeyDecisionThroughAt.extend (before := fun _ _ => before) (after := fun _ _ => after)
    path step

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
