import BtcLean.Impl.ISA.RV64.VerifyZeroReturn
import BtcLean.Impl.ISA.RV64.VerifyNullCheckSig
import BtcLean.Impl.ISA.RV64.VerifyNullResult

/-!
  # The RV64 CHECKSIG call with an encoded empty signature

  A matching hash causes the interpreter to pop the true item.
  The helper reads the same two vectors that the first interpreter
  published. Its return leaves the witness and original caller intact.

  Checked claims:
  * The successful comparison reaches the last opcode.
  * The linked CHECKSIG helper returns a false item for a null signature.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open Verify
open SequencePool (payload)
open VerifyWitness (away)
open VerifySequencePool (permissions)
open KeyHash (VectorAfterPair Decided VectorEqualSuccess VectorEntered VectorAtSigCall SigContext)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {s t out w u v z : State}
  {sig hash : List UInt8} {flags : Flags} {key : Script.Token} {array fresh : Word} {empty : Bool}

/-- A matching comparison in the selected locking interpreter releases
the true byte and resumes at the depth check with the original caller. -/
theorem NullHashEntry.passOfBound
    (h : NullHashEntry flags sig hash key array fresh s t)
    (bound : key.data.length ≤ 520)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash)
    (done : NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out)
    (pub : NullPublished flags hash key.data array fresh s t out w)
    (pair : VectorAfterPair hash [] key.data 0 (payload 1) array u (lockingFrame flags s w))
    (run : Decided hash [] key.data 0 (payload 1) array u v) :
    ∃ y, VectorEqualSuccess hash [] key.data 0 (payload 1) array v y
      (lockingFrame flags s w) := by
  obtain ⟨_, _, frame, regs⟩ := decisionCallerNull pair run
  have caller := h.returnStateOfBound (v := v) bound pub frame
  obtain ⟨a, drop, pc, _, saved, mem⟩ := run.vectorReleaseWith pair regs.1.1
    caller.cell caller.key size eq
  have active := run.vectorActiveWith pair (h.history size done) (by decide) bound
    drop saved mem (by
      intro r old
      have keep : LockKept v.mem a.mem := mem.symm ▸ LockKept.pop v.regs v.mem
      exact ⟨old.1, old.2.trans ((decisionKept run).trans keep)⟩)
  obtain ⟨_, _, _, _, inv, _⟩ := run
  obtain ⟨y, path, dest, live⟩ := active.afterPop pc size (saved.2.trans inv)
  exact ⟨y, ⟨a, drop, path⟩, dest, live⟩

/-- The original verifier supplies the outgoing error pointer.
The linked helper receives the two original vectors, the base script,
the checker and the same flags loaded from the interpreter frame. -/
private theorem NullHashEntry.invokeOfBound
    (h : NullHashEntry flags sig hash key array fresh s t)
    (bound : key.data.length ≤ 520) (size : hash.length = 20)
    (pub : NullPublished flags hash key.data array fresh s t out w)
    (start : VectorEntered hash [(0, []), (payload 1, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w)) :
    ∃ call, VectorAtSigCall hash [] key.data 0 (payload 1) array z call
        (lockingFrame flags s w) ∧
      KeyHash.NullSigCall hash key.data (payload 1) array z call (registers flags 13) ∧
      LockKept w.mem call.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, status, _⟩ := h.lock.call
  obtain ⟨call, entry⟩ := start.invokeWith size
    (fun _ saved => saved.1.symm ▸ (show s.regs 16 = 0x4000 from status))
    (fun _ saved => ⟨saved.1, saved.2.trans (.sigSetup _)⟩)
  obtain ⟨_, _, _, caller, _⟩ := entry.active.caller
  have bits : SigContext call (registers flags 13) := entry.bind
  have back := h.returnStateOfBound (v := call) bound pub caller.2
  obtain ⟨pos, fit, hdr, ⟨bytes, owned, slots⟩, rd⟩ := entry.active.store
  refine ⟨call, entry, ⟨entry.args, bits, entry.active.image, ?_, back.cell, back.key⟩, caller.2⟩
  exact ⟨pos, fit, hdr, ⟨bytes, owned.restrict moreLive,
    StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)⟩,
    StackItems.restrictFresh rd (fun _ h =>
      h.imp_left (StackItems.mono moreLive))⟩

/-- The actual CHECKSIG dispatch on an empty signature returns false
for every admitted key, with its original interpreter frame intact. -/
theorem NullHashEntry.resultOfBounds
    (h : NullHashEntry flags sig hash key array fresh s t)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (size : hash.length = 20)
    (pub : NullPublished flags hash key.data array fresh s t out w)
    (start : VectorEntered hash [(0, []), (payload 1, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w))
    (view : WitnessView permissions z.mem (s.regs 18) empty) :
    ∃ v, NullResult flags hash key.data array s w z v empty := by
  obtain ⟨first, entry, args, frame⟩ := h.invokeOfBound bounds.2 size pub start
  obtain ⟨pos, bound⟩ := bounds
  obtain ⟨u, v, back⟩ := args.finish (flags := flags) size pos bound
  have saved := h.returnStateOfBound (v := first) bound pub frame
  have ptr : s.regs 18 = 0x4900 := h.lock.witness
  rw [ptr] at view
  have before : WitnessView permissions first.mem 0x4900 empty := by
    refine ⟨view.1, view.2.1, ?_⟩
    rw [entry.mem, KeyHash.sigMemory_read _ (away (by decide)) (away (by decide)),
      KeyHash.sigMemory_read (a := 0x4900 + 8) _ (away (by decide)) (away (by decide))]
    exact view.2.2
  have reads : KeyHash.FullReads first.mem u.mem :=
    fun a n gap _ => back.frame a n (gap.storeField 1056 576 (by decide))
  obtain ⟨caller, witness⟩ := saved.onResult bound before reads back.helper
  refine ⟨v, ⟨first, u, entry, args, back⟩,
    back.resumeAt (dst := lockingFrame flags s v) entry rfl rfl ?_, caller, witness⟩
  intro r prior
  exact ⟨prior.1, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
