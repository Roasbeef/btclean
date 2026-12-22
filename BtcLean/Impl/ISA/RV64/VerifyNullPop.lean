import BtcLean.Impl.ISA.RV64.VerifyBackupPop
import BtcLean.Impl.ISA.RV64.VerifyVectorPass
import BtcLean.Impl.ISA.RV64.VerifyNullReturnState

/-!
  # Popping a successful comparison above a null signature

  Checked claims:
  * Deleting the comparison byte leaves the two original vectors at the position check.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open Verify
open BtcLean.Script (Flags)
open KeyHash (VectorAfterPair Decided)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]
open BtcLean.Impl.ISA.EvalImages
open KeyHash (VectorEqualSuccess)

/-- A matching comparison in the selected locking interpreter releases
the true byte and resumes at the depth check with the original caller. -/
theorem NullHashEntry.pass
    (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out)
    (pub : NullPublished flags hash key.data array fresh s t out w)
    (pair : VectorAfterPair hash [] key.data 0 (payload 1) array u (lockingFrame flags s w))
    (run : Decided hash [] key.data 0 (payload 1) array u v) :
    ∃ y, VectorEqualSuccess hash [] key.data 0 (payload 1) array v y
      (lockingFrame flags s w) := by
  obtain ⟨_, _, frame, regs⟩ := decisionCallerNull pair run
  have caller := h.returnState (v := v) seq pub frame
  obtain ⟨a, drop, pc, _, saved, mem⟩ := run.vectorReleaseWith pair regs.1.1
    caller.cell caller.key size eq
  have active := run.vectorActiveWith pair (h.history size done) (by decide) seq.bounds.2
    drop saved mem (by
      intro r old
      have keep : LockKept v.mem a.mem := mem.symm ▸ LockKept.pop v.regs v.mem
      exact ⟨old.1, old.2.trans ((decisionKept run).trans keep)⟩)
  obtain ⟨_, _, _, _, inv, _⟩ := run
  obtain ⟨y, path, dest, live⟩ := active.afterPop pc size (saved.2.trans inv)
  exact ⟨y, ⟨a, drop, path⟩, dest, live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
