import BtcLean.Impl.ISA.RV64.VerifyBackupReader
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyComplete
import BtcLean.Impl.ISA.RV64.VerifyVectorReadStack

/-!
  # The next allocation after a signature and an empty key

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
variable {sig : List UInt8} {flags : Flags} {signature : Script.Token}
open SequencePool (headers payload)
variable {cap : Nat}
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {w : State}
variable {y out : State}
open KeyHash (VectorReservation Supply)

/-- At the returned reader call, the measured allocator can
supply both buffers and the stack supports the saved region. -/
theorem ZeroKeyHashEntry.supply (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out)
    (pub : ZeroKeyPublished flags hash signature.data s t out w) :
    VectorReservation lockLive (firstPtr signature.data) 0 (headers 4) signature.data [] ∧
      Supply (firstPtr signature.data) 0 (headers 4) signature.data [] w lockLive := by
  obtain ⟨y, stack, next⟩ := pub.path
  have hist := h.history size done
  have early := hist.earlier (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1 (by decide)
  have pos := stack.index
  have tag : VerifySequencePool.index w.mem = 3 := by rw [next.2.2.1]; exact pos
  refine ⟨⟨moreLive, fun prev => protectedIncoming early (by simp) (by decide) prev⟩,
    rfl, tag, ?_, ?_⟩
  · exact VerifySequencePool.allocator (cap := 0)
      (belowReader early (by simp) (by decide : 4 ≤ 2000)) (by decide) _ _
  intro buf read path
  obtain ⟨eq, same⟩ := VerifySequencePool.readerAddress (n := 20) path (by decide)
  subst buf
  exact ⟨rfl, same.trans tag, insertFourth early rfl (same.trans tag)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
