import BtcLean.Impl.ISA.RV64.VerifyBackupDecisionThrough
import BtcLean.Impl.ISA.RV64.VerifyBackupPop

/-!
  # From EQUALVERIFY to CHECKSIG on the flagged RV64 path

  The Boolean belongs to the current comparison. Retain its publication
  and consume it on the same path before loading opcode 172.

  Checked claims:
  * A correct key hash leads to CHECKSIG on every permitted comparison reply.
  * The handler sees the original flags, caller, signature and public key.
  * A continuation can use the digest and the publication on this path.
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

open KeyHash (EqualSuccess Entered)

/-- All hash and comparison replies reach CHECKSIG in the very same
locking invocation. The continuation sees its digest, publication and entry. -/
def CheckSigThrough (flags : Flags) (sig hash : List UInt8) (signature key : Script.Token)
    (ptr address array fresh : Word) (s t : State) (next : State → State → State → Prop) : Prop :=
  DecisionThroughAt flags sig hash signature key ptr address array fresh s t (fun out w _ v =>
    ∃ y z, EqualSuccess hash signature.data key.data ptr address array v y
        (lockingFrame flags s w) ∧
      CheckedTrace permissions y z ∧
      Entered hash [(ptr, signature.data), (address, key.data)] array 4 4
        (0x10000 + 25) 172 2240 z (lockingFrame flags s w) ∧ next out w z)

/-- A matching hash consumes the true item, reads the last opcode
and dispatches CHECKSIG with the original signature and public key. -/
theorem HashEntry.checkSig
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash) :
    CheckSigThrough flags sig hash signature key ptr address array fresh s t
      (fun _ _ _ => True) := by
  unfold CheckSigThrough
  apply DecisionThroughAt.extend (before := fun _ _ _ _ => True) (h.decision seq size)
  intro out w u v done pub pair branch _
  obtain ⟨y, pass⟩ := h.pass seq size eq done pub pair branch
  obtain ⟨z, trace, start⟩ := pass.enter size
  exact ⟨y, z, pass, trace, start, trivial⟩

/-- Any continuation can start at the same CHECKSIG entry, keeping
the two earlier states that identify the hash and saved caller. -/
theorem CheckSigThrough.extend {before after : State → State → State → Prop}
    (path : CheckSigThrough flags sig hash signature key ptr address array fresh s t before)
    (step : ∀ out w z,
      DigestReturn flags signature.data key.data ptr address array fresh t out →
      Published flags hash signature.data key.data ptr address array fresh s t out w →
      Entered hash [(ptr, signature.data), (address, key.data)] array 4 4
        (0x10000 + 25) 172 2240 z (lockingFrame flags s w) →
      before out w z → after out w z) :
    CheckSigThrough flags sig hash signature key ptr address array fresh s t after := by
  unfold CheckSigThrough at path ⊢
  apply path.extend
  rintro out w _ _ done pub _ _ ⟨y, z, pass, trace, start, prior⟩
  exact ⟨y, z, pass, trace, start, step out w z done pub start prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
