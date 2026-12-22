import BtcLean.Impl.ISA.RV64.VerifyBackupSignaturePush
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodingSite

/-!
  # Deleting the signature under the RV64 consensus flags

  FindAndDelete can remove the twenty-byte hash push itself. Its return
  count controls a policy check in EvalChecksig, so this path uses the
  actual register word even when the input has this unusual shape.

  Checked claims:
  * Every consensus flag word clears the constant-script-code policy bit.
  * Cleanup reaches the first encoding call with the exact deletion result.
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

open KeyHash (Entered AtEncoding DeleteScan DeleteSteps deleteFrames CodeMemory)

omit supplied in
/-- Consensus leaves CONST_SCRIPTCODE clear, even if the signature
also occurs as an instruction in the locking script. -/
theorem noConstantCode (f : Flags) :
    (KeyHash.Bip66.argument f >>> 16) &&& 1 = 0 := by
  cases f
  decide +revert +kernel

/-- The signature reaches its encoding test after the actual deletion
scan and cleanup, carrying the original consensus word. -/
theorem HashEntry.encodingSite
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (start : Entered hash [(ptr, signature.data), (address, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w)) :
    ∃ first u, AtEncoding hash signature.data key.data ptr address array z first u
      (lockingFrame flags s w) := by
  obtain ⟨data, first, b, last, built⟩ := h.signaturePush seq size done pub start
  have bound := (seq.bounds signature (by simp)).2
  obtain ⟨a, invoked⟩ := built.invoke size
  have input := built.inputs invoked bound
  obtain ⟨loop, path, frame, init⟩ := invoked.begin input size
  obtain ⟨test, run, same, pc, regs, view⟩ := init.first size
  have scan : DeleteScan hash signature.data [] data 0 0 198 a test :=
    ⟨(DeleteSteps.checked path).trans run, deleteFrames frame same, pc, regs, view, by simp⟩
  obtain ⟨endTest, result⟩ := scan.complete size bound
  obtain ⟨ready, stage⟩ := result.ready size bound
  obtain ⟨back, del⟩ := stage.returned invoked size input.guard
  obtain ⟨u, clean⟩ := del.cleanupWith invoked (noConstantCode flags) input.size size bound
  have memory : CodeMemory hash signature.data key.data ptr address array first.regs u.mem := by
    rw [clean.mem]
    exact del.codeMemory built invoked size bound
  exact ⟨first, u, ⟨data, b, last, a, back, built, invoked, del, clean⟩, clean.pc, clean.live,
    memory, memory.image.checker size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
