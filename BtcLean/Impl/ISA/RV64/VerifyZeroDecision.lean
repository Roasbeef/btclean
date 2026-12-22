import BtcLean.Impl.ISA.RV64.VerifyZeroDigest
import BtcLean.Impl.ISA.RV64.VerifyNullDecisionThrough

/-!
  # The RV64 commitment comparison above a null signature

  The fourth slot receives the literal from the locking script.
  Both operands of EQUALVERIFY come from the same checked execution,
  including the earlier digest publication and reader allocation.

  Checked claims:
  * Every permitted digest and comparison reply reaches the Boolean branch.
  * The checked pair removal retains the signature and original key.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open Verify
open SequencePool (payload)
open VerifySequencePool (index)
open KeyHash (VectorReservation Supply)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {s t out w : State}
  {sig hash : List UInt8} {flags : Flags} {key : Script.Token} {array fresh : Word}

/-- At the returned reader call, the measured allocator can
supply both buffers and the stack supports the saved region. -/
private theorem NullHashEntry.supplyOfBound (h : NullHashEntry flags sig hash key array fresh s t)
    (bound : key.data.length ≤ 520) (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out)
    (pub : NullPublished flags hash key.data array fresh s t out w) :
    VectorReservation lockLive 0 (payload 1) array [] key.data ∧
      Supply 0 (payload 1) array [] key.data w lockLive := by
  obtain ⟨y, stack, next⟩ := pub.path
  have hist := h.history size done
  have early := hist.earlier (by decide) bound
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

/-- From the published digest, the checked interpreter pushes
the twenty-byte literal and passes the stack depth check. -/
private theorem NullHashEntry.pushOfBound (h : NullHashEntry flags sig hash key array fresh s t)
    (bound : key.data.length ≤ 520) (size : hash.length = 20)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out)
    (pub : NullPublished flags hash key.data array fresh s t out w) :
    ∃ z, NullCommitted flags hash key.data array fresh s t out w z := by
  obtain ⟨res, supply⟩ := h.supplyOfBound bound size done pub
  obtain ⟨y, stack, cont⟩ := pub.path
  have hist := h.history size done
  obtain ⟨u, read⟩ := cont.readFrom stack hist done.result supply res.1 size
  obtain ⟨dst, z, placed⟩ := read.vectorPlaceFrom cont stack hist done.result supply res size
  obtain ⟨_, mark, _⟩ := supply.2.2.2 _ _ read.1
  obtain ⟨_, path, tail⟩ := placed.1
  obtain ⟨rfl, next⟩ := VerifySequencePool.spare path mark (by decide)
  exact ⟨z, pub, ⟨u, read, placed⟩, (VerifySequencePool.unchanged tail).trans next,
    placed.vectorStoreFrom read cont stack hist supply res size⟩

/-- Both comparison results consume the committed operands and test
the resulting stack item under the actual verifier flags. -/
theorem NullHashEntry.decisionOfBounds (h : NullHashEntry flags sig hash key array fresh s t)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (size : hash.length = 20) :
    NullDecisionThrough flags sig hash key array fresh s t (fun _ _ => True) := by
  unfold NullDecisionThrough NullDecisionThroughAt
  apply (h.digestOfBounds bounds size).extend
  rintro out done _ _ ⟨w, pub⟩
  obtain ⟨z, push⟩ := h.pushOfBound bounds.2 size done pub
  have hist := h.history size done
  obtain ⟨call, trace, request⟩ := push.compare hist size
  refine ⟨w, z, call, push, trace, request, Memcmp.possible 20 call, ?_⟩
  intro reply answer
  obtain ⟨result, path, seen⟩ := request.test size answer
  obtain ⟨u, v, deleted, pair, branch⟩ := decidePairNull seen hist size bounds.2
  exact ⟨result, path, seen, u, v, deleted, pair, branch, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
