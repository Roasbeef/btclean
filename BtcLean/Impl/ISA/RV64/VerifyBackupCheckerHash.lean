import BtcLean.Impl.ISA.RV64.VerifyBackupEncodingThrough
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerHashEntry
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerReady

/-!
  # RV64 signature hash entry after the flagged encoding checks

  Both sides of the virtual call use the measured register word. The checked
  allocation and copies take the key length from the submitted key and the
  mode byte from the original nonempty signature.

  Checked claims:
  * An admitted checker call with a well-shaped key reaches SignatureHash.
  * The path keeps the allocation and both copies at the same caller states.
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

/-- The admitted encoding result leads to the original signature hash
method with the last byte removed from the signature vector. -/
theorem HashEntry.signatureHash {method : UInt8}
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (good : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (entered : KeyHash.Bip66.EnteredChecker flags hash signature.data key.data ptr address array
      call.regs u v) :
    ∃ a b q,
      KeyHash.CheckerAllocated hash signature.data key.data ptr address array call.regs v a ∧
      KeyHash.CheckerTransferred hash signature.data key.data ptr address array call.regs
        v.regs a b ∧
      KeyHash.AtSignatureHash hash signature.data key.data ptr address array call.regs v.regs
        method b q := by
  have ready : KeyHash.CheckerReady hash signature.data key.data ptr address array call.regs v
      (KeyHash.Bip66.argument flags) :=
    ⟨entered.pc, entered.args, entered.mapped, entered.access, entered.memory⟩
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  have space := (h.history size done).beforeBuffer bound (seq.bounds key (by simp)).2
  obtain ⟨a, allocated⟩ := ready.allocateSignature size good space pos bound
  have allowed := KeyHash.keyCopyLength good
  have kb : key.data.length ≤ 65 := by omega
  obtain ⟨b, copied⟩ := allocated.transferWith ready.args size pos bound kb
  obtain ⟨q, next⟩ := copied.callHashWith ready.args size last pos bound kb
  exact ⟨a, b, q, allocated, copied, next⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
