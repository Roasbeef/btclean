import BtcLean.Impl.ISA.RV64.VerifyBackupDecisionFrame

/-!
  # The complete flagged RV64 comparison path

  Carry a continuation through the two writes, two finalizations and
  the comparison. The heap and both branch states belong to one path.
  Later proofs can consume the exact states on either side of the
  Boolean publication.

  Checked claims:
  * Every legal comparison reply leads through the two releases and the branch.
  * Extending the execution preserves all previous service choices.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

/-- A continuation receives the exact digest, its publication state,
the two-item stack and the branch state on each path. -/
def DecisionThroughAt (flags : Flags) (sig hash : List UInt8) (signature key : Script.Token)
    (ptr address array fresh : Word) (s t : State)
    (next : State → State → State → State → Prop) : Prop :=
  DigestThrough flags sig hash signature key ptr address array fresh t (fun out =>
    ∃ w z call, Committed flags hash signature.data key.data ptr address array fresh s t out w z ∧
      CheckedTrace permissions z call ∧
      AtCompare hash signature.data key.data ptr address array call (lockingFrame flags s w) ∧
      (∃ reply, Memcmp.Reply 20 call reply) ∧
      ∀ reply, Memcmp.Reply 20 call reply →
        CheckedArrives permissions reply (fun result =>
          Compared hash signature.data key.data ptr address array result (lockingFrame flags s w) ∧
          ∃ u v, PairRemoved array result u ∧
            AfterPair hash signature.data key.data ptr address array u (lockingFrame flags s w) ∧
            Decided hash signature.data key.data ptr address array u v ∧ next out w u v))

/-- The locking path reaches the Boolean branch under all four
hash method choices and every permitted response to the comparison. -/
def DecisionThrough (flags : Flags) (sig hash : List UInt8) (signature key : Script.Token)
    (ptr address array fresh : Word) (s t : State) (next : State → State → Prop) : Prop :=
  DecisionThroughAt flags sig hash signature key ptr address array fresh s t
    (fun _ _ u v => next u v)

/-- Both comparison results consume the committed operands and test
the resulting stack item under the actual verifier flags. -/
theorem HashEntry.decision (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20) :
    DecisionThrough flags sig hash signature key ptr address array fresh s t (fun _ _ => True) := by
  unfold DecisionThrough DecisionThroughAt
  apply (h.compare seq size).extend
  rintro out done _ _ ⟨w, z, call, push, trace, request, possible, every⟩
  refine ⟨w, z, call, push, trace, request, possible, ?_⟩
  intro reply answer
  obtain ⟨result, path, seen⟩ := every reply answer
  obtain ⟨u, v, deleted, pair, branch⟩ := decidePair seen (h.history size done) size
    (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2
  exact ⟨result, path, seen, u, v, deleted, pair, branch, trivial⟩

/-- A continuation keeps the original publication when it uses
the caller's saved fields after the comparison. -/
theorem DecisionThroughAt.extend {before after : State → State → State → State → Prop}
    (path : DecisionThroughAt flags sig hash signature key ptr address array fresh s t before)
    (step : ∀ out w u v,
      DigestReturn flags signature.data key.data ptr address array fresh t out →
      Published flags hash signature.data key.data ptr address array fresh s t out w →
      AfterPair hash signature.data key.data ptr address array u (lockingFrame flags s w) →
      Decided hash signature.data key.data ptr address array u v →
      before out w u v → after out w u v) :
    DecisionThroughAt flags sig hash signature key ptr address array fresh s t after := by
  apply DigestThrough.extend path
  rintro out done _ _ ⟨w, z, call, push, trace, request, possible, every⟩
  refine ⟨w, z, call, push, trace, request, possible, ?_⟩
  intro reply answer
  obtain ⟨result, reached, seen, u, v, deleted, pair, branch, prior⟩ := every reply answer
  exact ⟨result, reached, seen, u, v, deleted, pair, branch,
    step out w u v done push.published pair branch prior⟩

/-- A continuation can consume the published digest, the two
remaining operands and the branch state without choosing a new path. -/
theorem DecisionThrough.extend {before after : State → State → Prop}
    (path : DecisionThrough flags sig hash signature key ptr address array fresh s t before)
    (step : ∀ out w u v,
      DigestReturn flags signature.data key.data ptr address array fresh t out →
      Published flags hash signature.data key.data ptr address array fresh s t out w →
      AfterPair hash signature.data key.data ptr address array u (lockingFrame flags s w) →
      Decided hash signature.data key.data ptr address array u v →
      before u v → after u v) :
    DecisionThrough flags sig hash signature key ptr address array fresh s t after := by
  exact DecisionThroughAt.extend (before := fun _ _ => before) (after := fun _ _ => after)
    path step

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
