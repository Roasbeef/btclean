import BtcLean.Impl.ISA.RV64.VerifyBackupCompare
import BtcLean.Impl.ISA.RV64.VerifyNullActive
import BtcLean.Impl.ISA.RV64.VerifyVectorCompared

/-!
  # The two twenty-byte operands of EQUALVERIFY

  Checked claims:
  * The linked comparison supplies the digest and commitment and tests every legal reply.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State}
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {key : Script.Token}
open SequencePool (payload)
variable {hash : List UInt8}
variable {u v w : State} {fresh : Word}
variable {z out : State}
open KeyHash (VectorHandlerHistory)
variable {right : List UInt8} {next : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)]
open KeyHash (VectorAtCompare VectorCompared)
variable {call reply result : State}

/-- The checked EQUALVERIFY dispatch reaches the resolved comparison
service with the digest below the literal and the caller still live. -/
theorem NullCommitted.compare
    (run : NullCommitted flags hash right array fresh s t out w z)
    (origin : VectorHandlerHistory sig hash [] right 0 (payload 1) array fresh out)
    (size : hash.length = 20) :
    CheckedArrives permissions z (fun call =>
      VectorAtCompare hash [] right 0 (payload 1) array call (lockingFrame flags s w)) := by
  have active := run.active origin size
  obtain ⟨_, _, placed⟩ := run.path
  obtain ⟨v, step, pc, _, ready⟩ :=
    active.advance placed.2.1 size (by decide) (active.image.suffix size)
  obtain ⟨u, next, entered⟩ :=
    ready.enter pc size (ready.image.suffix size) (by decide) rfl (by decide) (by decide)
      (by unfold Eval.CopiesOpcode; decide) (by decide) (fun _ => VerifySequenceFixture.access
        (by decide))
  rw [show Eval.opcodeOffset 136 2 = 1994 from by decide +kernel] at entered
  obtain ⟨_, stack, _⟩ := run.published.path
  obtain ⟨_, copy, _⟩ := stack.1
  obtain ⟨addr, _, _⟩ := copy.kept
  obtain ⟨call, path, request⟩ := entered.compare size addr
  exact ⟨call, (step.trans next).trans path, request⟩

/-- The same digest return and commitment push support every legal
comparison reply. Register s0 then records equality of the bytes. -/
theorem NullHashEntry.compare (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20) :
    NullDigestThrough flags sig hash key array fresh t (fun out =>
      ∃ w z call, NullCommitted flags hash key.data array fresh s t out w z ∧
        CheckedTrace permissions z call ∧
        VectorAtCompare hash [] key.data 0 (payload 1) array call (lockingFrame flags s w) ∧
        (∃ reply, Memcmp.Reply 20 call reply) ∧
        ∀ reply, Memcmp.Reply 20 call reply →
          CheckedArrives permissions reply (fun result =>
            VectorCompared hash [] key.data 0 (payload 1) array result
              (lockingFrame flags s w))) := by
  apply (h.stackHash seq size).extend
  rintro out done _ _ ⟨w, pub⟩
  obtain ⟨z, push⟩ := h.push seq size done pub
  obtain ⟨call, trace, reached⟩ := push.compare (h.history size done) size
  exact ⟨w, z, call, push, trace, reached, Memcmp.possible 20 call,
    fun _ answer => reached.test size answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
