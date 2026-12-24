import BtcLean.Impl.ISA.RV64.VerifyBackupDerFrame
import BtcLean.Impl.ISA.RV64.VerifyBackupSigCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Rejected

/-!
  # Recovering the RV64 caller at the DER rejection return

  The strict checker returns without consuming a stack operand. The
  interpreter recovers its two cursors and reader from memory outside the
  scratch writes and the public error slot.

  Checked claims:
  * The two cursor loads still return zero and the reader has its original capacity.
  * The saved verifier and interpreter registers survive the SIG_DER store.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

open KeyHash (VectorAtSigCall HelperReads deleteScratch)

/-- The helper's scratch writes and error publication preserve the interpreter
frames, the two empty cursors and the allocated reader header. -/
theorem HashEntry.afterDer
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (invoke : VectorAtSigCall hash signature.data key.data ptr address array z call
      (lockingFrame flags s w))
    (before : HelperReads call.mem u.mem)
    (bad : KeyHash.Bip66.Rejected flags hash signature.data key.data ptr address array
      call.regs u result) :
    ReturnState flags signature.data key.data s result.mem ∧
    readLE result.mem (child sp + 336) 8 = 0 ∧ readLE result.mem (child sp + 344) 8 = 0 ∧
    ∃ finish, Core.Output.Header result.mem (child sp + 312)
      (Core.SequencePool.reader 20) finish (Core.SequencePool.reader 20 + 20) := by
  obtain ⟨_, _, _, previous, _⟩ := invoke.active.caller
  have caller := h.returnState (v := call) seq pub previous.2
  have sa := (seq.bounds signature (by simp)).2
  have kb := (seq.bounds key (by simp)).2
  obtain ⟨written, nested, status⟩ := bad.writes
  have held := nestedHelper before nested
  have keep : ∀ i n : Nat, i + n ≤ 40 →
      readLE result.mem (child sp + 312 + word i) n =
        readLE call.mem (child sp + 312 + word i) n := by
    intro i n hi
    have gap : DisjointRead 0x4000 4 (child sp + 312) 40 := away (by decide)
    rw [status, (gap.field i n hi).read_store]
    exact helperField held (away (by decide)) (away (by decide)) i n hi
  obtain ⟨_, _, _, _, _, first, last, _⟩ := invoke.active.control
  obtain ⟨finish, vec⟩ := invoke.active.vector
  refine ⟨status.symm ▸ (caller.helper sa kb held).status sa kb 23,
    (keep 24 8 (by decide)).trans first, (keep 32 8 (by decide)).trans last, finish, ?_⟩
  exact vec.after fun i hi => keep i 8 (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
