import BtcLean.Impl.ISA.RV64.VerifyBackupMismatch
import BtcLean.Impl.ISA.RV64.VerifyVectorFailureFields
import BtcLean.Impl.ISA.RV64.VerifyVectorDecisionStack
import BtcLean.Impl.ISA.RV64.VerifyNullReturnState

/-!
  # Returning to the verifier after a mismatch

  Checked claims:
  * A mismatch sets error 11, releases the reader and restores the actual locking caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (VectorAfterPair Decided)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open KeyHash (ImageAt reportFailure releaseReaderFrom)

/-- On error 11 the interpreter deletes the reader and returns
to the same locking caller, with both frames and saved copy intact. -/
def NullMismatch (flags : Flags) (hash right : List UInt8) (s v out : State) : Prop :=
  (∃ start back, CheckedTrace permissions v start ∧
    start.pc = coreRV64EvalScriptBase + 538 ∧
    KeyHash.DeleteAt (Core.SequencePool.reader 20) 20
      (coreRV64EvalScriptBase + 606) start back ∧
    Returns permissions back (fun u => u = out)) ∧
  out.pc = coreRV64VerifyScriptBase + 328 ∧ out.regs 10 = 0 ∧
  NullReturnState flags right s out.mem ∧ GetOp.Restored s.regs out.regs ∧
  ImageAt hash out.mem ∧ (readLE out.mem 0x4000 4).truncate 32 = 11 ∧
  out.mem = storeLE 4 v.mem 0x4000 11

/-- A mismatch takes the error branch, releases the reader and returns
to the original verifier with zero in the result register and error 11. -/
theorem NullHashEntry.mismatch
    (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key)
    (pub : NullPublished flags hash key.data array fresh s t out w)
    (pair : VectorAfterPair hash [] key.data 0 (payload 1) array u (lockingFrame flags s w))
    (run : Decided hash [] key.data 0 (payload 1) array u v)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    ∃ back, NullMismatch flags hash key.data s v back := by
  obtain ⟨_, _, frame, regs⟩ := decisionCallerNull pair run
  have caller := h.returnState seq pub frame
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
    mem.symm ▸ caller.status seq.bounds.2 11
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
