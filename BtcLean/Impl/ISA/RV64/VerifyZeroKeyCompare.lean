import BtcLean.Impl.ISA.RV64.VerifyBackupCompare
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyActive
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

variable {op : UInt8}

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State}
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {signature : Script.Token}
open SequencePool (headers payload)
variable {hash : List UInt8}
variable {u v w : State}
variable {z out : State}
open KeyHash (EmptyHistory)
variable {right : List UInt8} {next : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)]
open KeyHash (VectorAtCompare VectorCompared)
variable {call reply result : State}

/-- The checked EQUALVERIFY dispatch reaches the resolved comparison
service with the digest below the literal and the caller still live. -/
theorem ZeroKeyCommitted.compare
    (run : ZeroKeyCommitted flags hash right s t out w z)
    (origin : EmptyHistory sig hash right [] (firstPtr right) 0 (headers 4) 0 out)
    (size : hash.length = 20) :
    CheckedArrives permissions z (fun call =>
      VectorAtCompare hash right [] (firstPtr right) 0 (headers 4) call
        (lockingFrame flags s w)) := by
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
theorem ZeroKeyHashEntry.compare (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ZeroKeyDigestThrough flags sig hash signature t (fun out =>
      ∃ w z call, ZeroKeyCommitted flags hash signature.data s t out w z ∧
        CheckedTrace permissions z call ∧
        VectorAtCompare hash signature.data [] (firstPtr signature.data) 0
          (headers 4) call (lockingFrame flags s w) ∧
        (∃ reply, Memcmp.Reply 20 call reply) ∧
        ∀ reply, Memcmp.Reply 20 call reply →
          CheckedArrives permissions reply (fun result =>
            VectorCompared hash signature.data [] (firstPtr signature.data) 0 (headers 4) result
              (lockingFrame flags s w))) := by
  apply (h.stackHash seq size).extend
  rintro out done _ _ ⟨w, pub⟩
  obtain ⟨z, push⟩ := h.push seq size done pub
  obtain ⟨call, trace, reached⟩ := push.compare (h.history size done) size
  exact ⟨w, z, call, push, trace, reached, Memcmp.possible 20 call,
    fun _ answer => reached.test size answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
