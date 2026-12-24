import BtcLean.Impl.ISA.RV64.VerifyBackupDerState
import BtcLean.Impl.ISA.RV64.VerifyBackupDerFailure
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReaderEpilogue

/-!
  # The flagged RV64 interpreter return after SIG_DER

  The encoding helper restored the original registers and reported a
  zero operation status. The interpreter releases its reader and returns
  the same zero to the VerifyScript call that installed the locking frame.

  Checked claims:
  * The status word remains SIG_DER through the checked interpreter return.
  * The reached verifier state retains the two original operands.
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

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open KeyHash (VectorAtSigCall HelperReads releaseReaderFrom ImageAt)
open Eval.Payload.Sequence (Store)
open VerifySequenceFixture (live)

/-- EvalScript returns to VerifyScript with the original frame, two
active operands and the error raised by the signature checker. -/
def DerExit (flags : Flags) (hash left right : List UInt8) (ptr address array : Word)
    (s result back : State) : Prop :=
  (∃ start stop, CheckedTrace permissions result start ∧
    start.pc = coreRV64EvalScriptBase + 538 ∧
    KeyHash.DeleteAt (Core.SequencePool.reader 20) 20
      (coreRV64EvalScriptBase + 606) start stop ∧
    Returns permissions stop (· = back)) ∧
  back.pc = coreRV64VerifyScriptBase + 328 ∧ back.regs 10 = 0 ∧
  ReturnState flags left right s back.mem ∧ GetOp.Restored s.regs back.regs ∧
  ImageAt hash back.mem ∧ (readLE back.mem 0x4000 4).truncate 32 = 23 ∧
  Store permissions live back.mem (sp + 56) [(ptr, left), (address, right)]
    array 4 (Core.SequencePool.reader 20) 20 ∧ back.mem = result.mem

/-- The linked CHECKSIG error branch releases the reader and returns
to the original locking caller while preserving its operand stack. -/
theorem HashEntry.derExit
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (size : hash.length = 20)
    (seq : Spend.PushSequence sig [signature, key])
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (invoke : VectorAtSigCall hash signature.data key.data ptr address array z call
      (lockingFrame flags s w))
    (before : HelperReads call.mem u.mem)
    (bad : KeyHash.Bip66.Rejected flags hash signature.data key.data ptr address array
      call.regs u result) :
    ∃ back, DerExit flags hash signature.data key.data ptr address array s result back := by
  obtain ⟨caller, first, last, finish, head⟩ := h.afterDer seq pub invoke before bad
  obtain ⟨r, _, _, prior, regs⟩ := invoke.active.caller
  have same : r = s.regs := prior.1
  subst r
  obtain ⟨top, gp, tp, _⟩ := regs.1
  obtain ⟨_, stack, global, thread, _⟩ := bad.restored
  have image := bad.memory.image
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨a, path, loc, spEq, gpEq, tpEq, failed, empty, stop, mem⟩ :=
    failedCheckSig mapped ex (stack.trans top) bad.failed first last
  rw [← bad.pc.trans invoke.args.2.1] at path
  have current := image.trace path
  have now : ReturnState flags signature.data key.data s a.mem := mem.symm ▸ caller
  rw [← mem] at head
  obtain ⟨last, release, beforeRet, back, run, ret, step, pc, restore, no, finalMem⟩ :=
    releaseReaderFrom (cap := 20) (by decide) (r := s.regs) (q := registers flags)
      ⟨s, now.call, rfl⟩ now.inner
      now.cell now.key current size loc spEq (gpEq.trans (global.trans gp))
      (tpEq.trans (thread.trans tp)) empty stop head
  have saved := finalMem.trans mem
  have owned := KeyHash.store_of_slots bad.memory.store.toSlots
    (by simp [(seq.bounds signature (by simp)).1, (seq.bounds key (by simp)).1])
  exact ⟨back, ⟨a, last, path, loc, release, beforeRet, back, run, ret, step, rfl⟩,
    pc.trans caller.call.2.1, no.trans failed, saved.symm ▸ caller, restore, saved.symm ▸ image,
    saved.symm ▸ bad.status, saved.symm ▸ owned, saved⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
