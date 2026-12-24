import BtcLean.Impl.ISA.RV64.VerifyBackupMethodFrame
import BtcLean.Impl.ISA.RV64.VerifyBackupResultFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterDigestWrites

/-!
  # The checked RV64 signature reply reaches the interpreter

  The saved return address belongs to the method selected under the
  original flags. Its caller tests NULLFAIL only on a false reply.
  The consensus mask leaves that bit clear.

  Checked claims:
  * Both Boolean replies release the original signature allocation.
  * The caller reads the exact reply byte at the next interpreter instruction.
  * The active stack still protects the reserved P2SH copy.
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
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

open KeyHash (AtEncoding AtSignatureHash GlobalRegs HashPost FullReads PubWrites
  CheckerResumed AtPubParse CheckerRelease HelperReturned FramedResult)
variable {digest : Hash256} {entry : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

omit supplied in
/-- NULLFAIL is clear in every consensus word supplied to the helper. -/
theorem noNullFail (f : Flags) :
    (KeyHash.Bip66.argument f >>> 14) &&& 1 = 0 := by
  cases f
  decide +revert +kernel

/-- After the virtual call, the checker frees its copy and the helper returns
the exact decision byte in the original interpreter's stack frame. -/
theorem methodRelease
    (enc : KeyHash.AtEncoding hash left right ptr address array z first site
      (lockingFrame flags s w))
    (entered : KeyHash.Bip66.EnteredChecker flags hash left right ptr address array
      first.regs site v)
    (grant : KeyHash.CheckerAllocated hash left right ptr address array first.regs v a)
    (copy : KeyHash.CheckerTransferred hash left right ptr address array first.regs v.regs a b)
    (call : KeyHash.AtSignatureHash hash left right ptr address array first.regs v.regs
      method b q)
    (writes : KeyHash.LegacyWriter.ResultWrites q.mem x.mem)
    (start : CheckerResumed hash left right ptr address array first.regs v.regs digest x)
    (parse : AtPubParse right x entry p)
    (size : hash.length = 20) (pos : 0 < left.length) (bound : left.length ≤ 520)
    (pc : y.pc = coreRV64CheckECDSASignatureBase + 342)
    (restored : GetOp.Restored entry.regs y.regs) (frame : PubWrites x.mem y.mem)
    (ok : Bool) (value : y.regs 10 = if ok then 1 else 0) :
    ∃ u final, CheckerRelease left.length v.regs y u ∧ HelperReturned ok first u final ∧
      FullReads first.mem u.mem ∧ FramedResult hash left right ptr address array ok final
        (lockingFrame flags s final) := by
  obtain ⟨origin, reads, fixed⟩ := methodFrame enc entered grant copy call bound
  obtain ⟨link, _, _, _, _, _, one, live⟩ := entered.args
  have saved : KeyHash.CheckLive array v.regs (lockingFrame flags s w).flags := live
  obtain ⟨u, release⟩ := parse.release start.after size pos bound saved.1 (by rw [link]; decide)
    pc restored frame
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, loc, keep, bit, mem⟩ :=
    release
  have full : FullReads first.mem u.mem := by
    intro a k gap buf
    rw [mem, frame _ _ (gap.storeField 0 (KeyHash.deleteFrame.toNat - 0x7000) (by decide)),
      writes _ _ (gap.storeField 0 (KeyHash.deleteFrame.toNat - 0x7000) (by decide))
        (gap.storeField 1200 32 (by decide))]
    exact reads _ _ (gap.storeField 1056 576 (by decide)) buf
  have slot : u.regs 24 = v.regs 24 := keep.2.2.2.2.2.2.2.2.2.2.2.2.1
  have inputs := frame.inputs start.memory.inputs size
  rw [← mem] at inputs
  obtain ⟨final, ret⟩ :=
    KeyHash.finishHelperWith (ctx := lockingFrame flags s w) ok (noNullFail flags) origin size
    (loc.trans link) (saved.restored keep) (slot.trans one) (bit.trans value)
    (fixed.trans (.of_restored keep)) inputs
  refine ⟨u, final, release, ret, full,
    ret.resumeAt (dst := lockingFrame flags s final) origin grant.keyed
      (ret.resultReads origin full) rfl rfl ?_ inputs⟩
  intro r h
  exact ⟨h.1, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
