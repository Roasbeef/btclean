import BtcLean.Impl.ISA.RV64.VerifyNullMismatch

/-!
  # The RV64 return frame and the failed equality branch

  The locking interpreter and verifier saved their registers before
  HASH160. Preserving both frames and the optional copy through the
  comparison requires only the key length bound.

  Checked claims:
  * Both comparison branches preserve the caller and guard.
  * A mismatch releases the reader and returns error 11 to the verifier.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open Verify
open BtcLean.Impl.ISA.EvalImages
open SequencePool (payload)
open VerifyWitness (sp away)
open KeyHash (PreservesCaller VectorAfterPair Decided reportFailure releaseReaderFrom)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {s t out w u v : State}
  {sig hash : List UInt8} {flags : Flags} {key : Script.Token} {array fresh : Word}

/-- The registers saved at entry to each function and the matching
P2SH copy remain available after both releases and the Boolean write. -/
theorem NullHashEntry.returnStateOfBound
    (h : NullHashEntry flags sig hash key array fresh s t)
    (bound : key.data.length ≤ 520)
    (pub : NullPublished flags hash key.data array fresh s t out w)
    (frame : LockKept w.mem v.mem) :
    NullReturnState flags key.data s v.mem := by
  obtain ⟨old, exit⟩ := h.exit
  have kept : PreservesCaller t.mem w.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, same⟩, _⟩ := pub.path
    exact same
  have inner : Verify.Keeps (child sp) 1624 1744 t.mem w.mem := by
    intro off lo hi
    apply kept <;> rw [BitVec.toNat_add, show (child sp).toNat = 0x7660 by decide] <;> omega
  have outer : Verify.Keeps sp 600 720 t.mem w.mem := by
    intro off lo hi
    apply kept <;> rw [BitVec.toNat_add, show sp.toNat = 0x7d30 by decide] <;> omega
  refine ⟨h.lock.call, ⟨old, exit.saved, Verify.Keeps.trans exit.kept (inner.trans frame.inner)⟩,
    h.outer.after (outer.trans frame.outer), frame.bit.trans pub.bit,
    frame.savedNull pub.saved bound, ?_, ?_⟩
  · exact (frame.external (by decide) (by decide)).trans
      ((kept _ (by decide) (by decide) (by decide)).trans exit.check.2.1)
  · exact (frame.external (by decide) (by decide)).trans
      ((kept _ (by decide) (by decide) (by decide)).trans exit.check.2.2.2.2.2.1)

/-- A mismatch takes the error branch, releases the reader and returns
to the original verifier with zero in the result register and error 11. -/
theorem NullHashEntry.mismatchOfBound
    (h : NullHashEntry flags sig hash key array fresh s t)
    (bound : key.data.length ≤ 520)
    (pub : NullPublished flags hash key.data array fresh s t out w)
    (pair : VectorAfterPair hash [] key.data 0 (payload 1) array u (lockingFrame flags s w))
    (run : Decided hash [] key.data 0 (payload 1) array u v)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    ∃ back, NullMismatch flags hash key.data s v back := by
  obtain ⟨_, _, frame, regs⟩ := decisionCallerNull pair run
  have caller := h.returnStateOfBound bound pub frame
  obtain ⟨first, last, vec⟩ := run.vectorFields pair
  obtain ⟨_, entry, _, bit, _, _, image, _⟩ := run
  rw [decide_eq_false different] at entry bit
  change v.pc = coreRV64EvalScriptBase + 15818 at entry
  obtain ⟨_, link, _, _, _, _, _, _, err, _⟩ := caller.call
  obtain ⟨top, gp, tp, _, _, status⟩ := regs.1
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨a, path, loc, stack, global, thread, failed, empty, stop, mem⟩ :=
    reportFailure mapped ex top (status.trans err) bit first last
  rw [← entry] at path
  have current := image.trace path
  have now : NullReturnState flags key.data s a.mem :=
    mem.symm ▸ caller.status bound 11
  have head : Core.Output.Header a.mem (child sp + 312)
      (Core.SequencePool.reader 20) (Core.SequencePool.reader 20)
      (Core.SequencePool.reader 20 + 20) := by
    rw [mem]
    have gap : DisjointRead 0x4000 4 (child sp + 312) 24 := away (by decide)
    exact vec.after fun i hi => (gap.field i 8 hi).read_store ..
  obtain ⟨back, drop, prior, out, run, ret, step, pc, restore, no, same⟩ :=
    releaseReaderFrom (cap := 20) (by decide) (r := s.regs) (q := registers flags)
      ⟨s, now.call, rfl⟩ now.inner
      now.cell now.key current size loc stack (global.trans gp) (thread.trans tp) empty stop head
  have loaded := (drop.image current).trace (run.tail step)
  refine ⟨out, ⟨a, back, path, loc, drop, prior, out, run, ret, step, rfl⟩,
    pc.trans link, no.trans failed, same.symm ▸ now, restore, loaded, ?_,
    same.trans mem⟩
  rw [same, mem, readLE_store32]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
