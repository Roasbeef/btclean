import BtcLean.Impl.ISA.RV64.VerifyBackupCheckerHash
import BtcLean.Impl.ISA.RV64.VerifyBackupDerFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigFrame

/-!
  # A protected caller across the RV64 checker entry

  The two encoding calls, allocation, vector header and byte transfer may
  modify their own storage. The original helper frame records exactly which
  reads remain equal at the signature hash entry.

  Checked claims:
  * The mode byte and key transfer leave the saved flag and witness reads intact.
  * Both platform registers remain available to the caller.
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

variable [supplied : Core.CallerMemory (BitVec 64)] {ctx : KeyHash.LoopFrame}

/-- All writes up to the signature hash call remain inside the two scratch
areas known to the original caller, and the platform registers are preserved. -/
theorem methodFrame
    (enc : KeyHash.AtEncoding hash left right ptr address array z first site ctx)
    (entered : KeyHash.Bip66.EnteredChecker flags hash left right ptr address array
      first.regs site v)
    (grant : KeyHash.CheckerAllocated hash left right ptr address array first.regs v a)
    (copy : KeyHash.CheckerTransferred hash left right ptr address array first.regs v.regs a b)
    (call : KeyHash.AtSignatureHash hash left right ptr address array first.regs v.regs
      method b q)
    (bound : left.length ≤ 520) :
    KeyHash.VectorAtSigCall hash left right ptr address array z first ctx ∧
    KeyHash.HelperReads first.mem q.mem ∧ KeyHash.GlobalRegs first.regs v.regs := by
  obtain ⟨invoked, reads, fixed⟩ := enc.preserved bound
  obtain ⟨p, accepted, _, mem, more⟩ := entered.path
  have before : KeyHash.HelperReads first.mem v.mem :=
    mem.symm ▸ nestedHelper reads accepted.writes
  have granted := nestedHelper before (KeyHash.checkerInside grant.frame)
  refine ⟨invoked, ?_, (fixed.trans accepted.globals).trans more⟩
  obtain ⟨prior, _, _, init, copied⟩ := copy.path
  intro x k gap buf
  rw [call.mem, KeyHash.takeMode_frame _ _ _ _ (gap.storeField 128 8 (by decide)),
    copied.1 _ _ (buf.storeField 0 left.length (by omega)), init,
    KeyHash.prepareSignature_frame _ _ _ _ (gap.storeField 112 32 (by decide))]
  exact granted x k gap buf

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
