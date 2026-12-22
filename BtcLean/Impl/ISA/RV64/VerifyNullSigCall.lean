import BtcLean.Impl.ISA.RV64.VerifyBackupSigCall
import BtcLean.Impl.ISA.RV64.VerifyNullCheckSig
import BtcLean.Impl.ISA.RV64.VerifyVectorBound
import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullReturned

/-!
  # Binding a null signature to the checked helper

  Checked claims:
  * The exact call frame supplies the original flag word, key vector and canary.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]
open KeyHash (VectorAtSigCall VectorEntered SigContext)

/-- The original verifier supplies the outgoing error pointer.
The linked helper receives the two original vectors, the base script,
the checker and the same flags loaded from the interpreter frame. -/
theorem NullHashEntry.invoke
    (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20)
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
  have back := h.returnState (v := call) seq pub caller.2
  obtain ⟨pos, fit, hdr, ⟨bytes, owned, slots⟩, rd⟩ := entry.active.store
  refine ⟨call, entry, ⟨entry.args, bits, entry.active.image, ?_, back.cell, back.key⟩, caller.2⟩
  exact ⟨pos, fit, hdr, ⟨bytes, owned.restrict moreLive,
    StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)⟩,
    StackItems.restrictFresh rd (fun _ h =>
      h.imp_left (StackItems.mono moreLive))⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
