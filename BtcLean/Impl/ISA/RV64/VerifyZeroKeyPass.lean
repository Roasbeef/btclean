import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceAll
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPopActive
import BtcLean.Impl.ISA.RV64.VerifyVectorPopTrue
import BtcLean.Impl.ISA.RV64.VerifyVectorCheckSig
import BtcLean.Impl.ISA.RV64.VerifyVectorBound
import BtcLean.Impl.ISA.RV64.VerifyNullPop

/-!
  # A matching commitment for an empty RV64 public key

  The successful comparison allocates one true byte. The linked pop
  releases that byte and leaves the signature and empty key in their
  original slots.

  Checked claims:
  * All admitted hash and comparison replies reach the linked
    CHECKSIG dispatch on a match, with both input vectors intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

open Core.SequencePool (headers payload)
open BtcLean.Script (Flags)
open KeyHash (VectorAfterPair Decided VectorEqualSuccess VectorEntered VectorAtSigCall SigContext)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v w z out call y result : State} {sig hash xs : List UInt8}
  {signature : Script.Token} {op : UInt8} {flags : Flags}

/-- The successful EQUALVERIFY pop releases its true byte and
restores the original signature and the empty key. -/
theorem ZeroKeyHashEntry.pass
    (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op)
    (size : hash.length = 20) (eq : Hash160.hash160 [] = hash)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out)
    (pub : ZeroKeyPublished flags hash signature.data s t out w)
    (pair : VectorAfterPair hash signature.data [] (firstPtr signature.data) 0
      (headers 4) u (lockingFrame flags s w))
    (run : Decided hash signature.data [] (firstPtr signature.data) 0 (headers 4) u v) :
    ∃ y, VectorEqualSuccess hash signature.data [] (firstPtr signature.data) 0 (headers 4)
      v y (lockingFrame flags s w) := by
  obtain ⟨_, _, frame, regs⟩ := decisionCallerZeroKey pair run
  have caller := h.returnState (v := v) seq pub frame
  obtain ⟨a, drop, pc, _, saved, mem⟩ := run.vectorReleaseWith pair regs.1.1
    caller.cell caller.key size eq
  have bound := (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1
  have active := run.emptyActiveWith pair (h.history size done) bound (by decide)
    drop saved mem (by
      intro r old
      have keep : LockKept v.mem a.mem := mem.symm ▸ LockKept.pop v.regs v.mem
      exact ⟨old.1, old.2.trans ((decisionKept run).trans keep)⟩)
  obtain ⟨_, _, _, _, inv, _⟩ := run
  obtain ⟨y, path, dest, live⟩ := active.afterPop pc size (saved.2.trans inv)
  exact ⟨y, ⟨a, drop, path⟩, dest, live⟩

/-- Every response path ends at the CHECKSIG handler with the
two inputs and a continuation indexed by this same caller. -/
def ZeroKeyCheckSigThrough (flags : Flags) (sig hash : List UInt8) (signature : Script.Token)
    (s t : State) (next : State → State → State → Prop) : Prop :=
  ZeroKeyDecisionThroughAt flags sig hash signature s t (fun out w _ v =>
    ∃ y z, VectorEqualSuccess hash signature.data [] (firstPtr signature.data) 0
      (headers 4) v y (lockingFrame flags s w) ∧
      CheckedTrace permissions y z ∧
      VectorEntered hash [(firstPtr signature.data, signature.data), (0, [])] (headers 4) 4 4
        (0x10000 + 25) 172 2240 z (lockingFrame flags s w) ∧ next out w z)

/-- If the locking commitment matches, every digest and comparison
reply reaches CHECKSIG with the original two operands. -/
theorem ZeroKeyHashEntry.checkSig
    (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op)
    (size : hash.length = 20) (eq : Hash160.hash160 [] = hash) :
    ZeroKeyCheckSigThrough flags sig hash signature s t (fun _ _ _ => True) := by
  apply ZeroKeyDecisionThroughAt.extend (before := fun _ _ _ _ => True) (h.decision seq size)
  intro out w u v done pub pair branch _
  obtain ⟨y, pass⟩ := h.pass seq size eq done pub pair branch
  obtain ⟨z, trace, start⟩ := pass.enter size
  exact ⟨y, z, pass, trace, start, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
