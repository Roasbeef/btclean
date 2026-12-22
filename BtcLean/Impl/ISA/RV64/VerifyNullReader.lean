import BtcLean.Impl.ISA.RV64.VerifyBackupReader
import BtcLean.Impl.ISA.RV64.VerifyNullComplete
import BtcLean.Impl.ISA.RV64.VerifyVectorReadStack

/-!
  # The next allocation after the empty signature and key

  Checked claims:
  * The next reader may install the commitment without disturbing the saved array.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State} {buf : Word} {n : Nat}
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {key : Script.Token}
open SequencePool (payload)
variable {cap : Nat}
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {w : State} {fresh : Word}
variable {y out : State}
open KeyHash (VectorReservation Supply)
open VerifySequencePool (index)

/-- At the returned reader call, the measured allocator can
supply both buffers and the stack supports the saved region. -/
theorem NullHashEntry.supply (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out)
    (pub : NullPublished flags hash key.data array fresh s t out w) :
    VectorReservation lockLive 0 (payload 1) array [] key.data ∧
      Supply 0 (payload 1) array [] key.data w lockLive := by
  obtain ⟨y, stack, next⟩ := pub.path
  have hist := h.history size done
  have early := hist.earlier (by decide) seq.bounds.2
  have pos := stack.indexFrom hist
  have tag : index w.mem = 3 := by rw [next.2.2.1]; exact pos
  obtain ⟨_, copy, _⟩ := stack.1
  obtain ⟨rfl, _, _⟩ := copy.kept
  refine ⟨⟨moreLive, fun prev => protectedIncoming early (by simp) (by decide) prev⟩,
    rfl, tag, ?_, ?_⟩
  · exact VerifySequencePool.allocator (cap := 0)
      (belowReader early (by simp) (by decide : 4 ≤ 2000)) (by decide) _ _
  intro buf read path
  obtain ⟨eq, same⟩ := VerifySequencePool.readerAddress (n := 20) path (by decide)
  subst buf
  exact ⟨rfl, same.trans tag, insertFourth early rfl (same.trans tag)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
