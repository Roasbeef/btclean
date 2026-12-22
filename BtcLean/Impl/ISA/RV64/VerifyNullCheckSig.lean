import BtcLean.Impl.ISA.RV64.VerifyBackupCheckSig
import BtcLean.Impl.ISA.RV64.VerifyNullPop
import BtcLean.Impl.ISA.RV64.VerifyVectorCheckSig

/-!
  # Dispatching the final opcode with an empty signature

  Checked claims:
  * Matching key bytes reach CHECKSIG through every scratch and comparison choice.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]
open KeyHash (VectorEqualSuccess VectorEntered)

/-- All hash and comparison replies reach CHECKSIG in the very same
locking invocation. The continuation sees its digest, publication and entry. -/
def NullCheckSigThrough (flags : Flags) (sig hash : List UInt8) (key : Script.Token)
    (array fresh : Word) (s t : State) (next : State → State → State → Prop) : Prop :=
  NullDecisionThroughAt flags sig hash key array fresh s t (fun out w _ v =>
    ∃ y z, VectorEqualSuccess hash [] key.data 0 (payload 1) array v y
        (lockingFrame flags s w) ∧
      CheckedTrace permissions y z ∧
      VectorEntered hash [(0, []), (payload 1, key.data)] array 4 4
        (0x10000 + 25) 172 2240 z (lockingFrame flags s w) ∧ next out w z)

/-- A matching hash consumes the true item, reads the last opcode
and dispatches CHECKSIG with the original signature and public key. -/
theorem NullHashEntry.checkSig
    (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash) :
    NullCheckSigThrough flags sig hash key array fresh s t
      (fun _ _ _ => True) := by
  unfold NullCheckSigThrough
  apply NullDecisionThroughAt.extend (before := fun _ _ _ _ => True) (h.decision seq size)
  intro out w u v done pub pair branch _
  obtain ⟨y, pass⟩ := h.pass seq size eq done pub pair branch
  obtain ⟨z, trace, start⟩ := pass.enter size
  exact ⟨y, z, pass, trace, start, trivial⟩

/-- Any continuation can start at the same CHECKSIG entry, keeping
the two earlier states that identify the hash and saved caller. -/
theorem NullCheckSigThrough.extend {before after : State → State → State → Prop}
    (path : NullCheckSigThrough flags sig hash key array fresh s t before)
    (step : ∀ out w z,
      NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out →
      NullPublished flags hash key.data array fresh s t out w →
      VectorEntered hash [(0, []), (payload 1, key.data)] array 4 4
        (0x10000 + 25) 172 2240 z (lockingFrame flags s w) →
      before out w z → after out w z) :
    NullCheckSigThrough flags sig hash key array fresh s t after := by
  unfold NullCheckSigThrough at path ⊢
  apply path.extend
  rintro out w _ _ done pub _ _ ⟨y, z, pass, trace, start, prior⟩
  exact ⟨y, z, pass, trace, start, step out w z done pub start prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
