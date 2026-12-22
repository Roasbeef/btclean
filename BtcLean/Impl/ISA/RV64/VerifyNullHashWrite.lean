import BtcLean.Impl.ISA.RV64.VerifyBackupHashWrite
import BtcLean.Impl.ISA.RV64.VerifyNullDigestInputs
import BtcLean.Impl.ISA.RV64.VerifyVectorWrite

/-!
  # The first SHA-256 method for the selected key

  Checked claims:
  * Write receives the key duplicated by this particular interpreter call.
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
open VerifySequenceFixture (live)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {key : Script.Token}
open Eval.Payload.Sequence (protect)
open SequencePool (payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {u v : State} {fresh : Word}

/-- The linked caller enters SHA-256 Write on the duplicate, with
the actual handler state retained in the allocation witness. -/
theorem NullHashEntry.write (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20) :
    ∃ x, KeyHash.VectorWriting sig hash [] key.data 0 (payload 1) array fresh x (Eq t) := by
  have start := h.inputs size
  have space := h.space seq
  have ready : Heap.Fresh (protect live
      [(0, []), (payload 1, key.data), (fresh, key.data)] array 4)
        permissions.readable permissions.writable 0 0 (SequencePool.reader 20) 20 :=
    StackItems.restrictFresh space (fun _ held =>
      held.elim (fun older => .inl (StackItems.mono moreLive older)) .inr)
  obtain ⟨call, out, buffer⟩ := start.acquire (sig := sig) (start := Eq t) rfl ready
  obtain ⟨back, u, reached⟩ := buffer.beginVectorSha start size
  obtain ⟨v, ctor⟩ := reached.callSha start size
  exact ctor.write seq.bounds.1

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
