import BtcLean.Impl.ISA.RV64.VerifyBothNullReturn
import BtcLean.Impl.ISA.RV64.VerifyBothNullFrame
import BtcLean.Impl.ISA.RV64.VerifyNullResumed

/-!
  # The matched RV64 CHECKSIG call with two empty arguments

  Both concrete argument headers are null. The checked call and its
  return use the original interpreter frame, even when P2SH saved a
  second copy of the unlocking stack.

  Checked claims:
  * The caller receives a zero byte at the real continuation.
    It still has its two original stack slots, saved registers and
    selected witness view.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

open Core.SequencePool (headers payload)
open BtcLean.Script (Flags)
open KeyHash (VectorAfterPair Decided VectorEqualSuccess VectorEntered VectorAtSigCall SigContext)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v w z out call y result : State} {sig hash xs : List UInt8}
  {signature : Script.Token} {op : UInt8} {flags : Flags}

open KeyHash (NullSigCall NullSigResult VectorFramedResult)

/-- Two zero-length arguments supply the actual headers and
canary expected by the linked null-signature checker. -/
theorem ZeroKeySigCall.both (h : ZeroKeySigCall flags hash [] s w z call) :
    NullSigCall hash [] 0 (headers 4) z call (KeyHash.Bip66.argument flags) := by
  obtain ⟨pos, fit, hdr, ⟨bytes, owned, slots⟩, rd⟩ := h.entry.active.store
  refine ⟨h.entry.args, h.context, h.entry.active.image, ?_, h.saved.cell, h.saved.key⟩
  exact ⟨pos, fit, hdr, ⟨bytes, owned.restrict moreLive,
    StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)⟩,
    StackItems.restrictFresh rd (fun _ h =>
      h.imp_left (StackItems.mono moreLive))⟩

/-- The actual helper return gives the interpreter a cleared result byte
with the original witness and saved registers. -/
theorem ZeroKeySigCall.bothResult {empty : Bool}
    (h : ZeroKeySigCall flags hash [] s w z call) (size : hash.length = 20)
    (view : WitnessView permissions call.mem 0x4900 empty) :
    ∃ u v, NullSigResult call u v ∧ KeyHash.EmptyKeySigPath call u ∧
      VectorFramedResult hash [] [] 0 0 (headers 4) false v (lockingFrame flags s v) ∧
      ZeroKeyReturnState flags [] s v.mem ∧ WitnessView permissions v.mem 0x4900 empty := by
  obtain ⟨u, v, back, direct⟩ := h.both.finishEmptyKey size
  have reads : KeyHash.FullReads call.mem u.mem :=
    fun a n gap _ => back.frame a n (gap.storeField 1056 576 (by decide))
  refine ⟨u, v, back, direct, back.resumeAt (dst := lockingFrame flags s v) h.entry rfl rfl ?_,
    h.saved.onResult (by decide) view reads back.helper⟩
  intro r prior
  exact ⟨prior.1, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
