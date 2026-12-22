import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyReturned

/-!
  # The flagged checker after SignatureHash returns

  Use a single return description for the short constant and ordinary
  serialized digests. In each case the return instruction consumes
  the same checker link and restores the caller's register values.

  Checked claims:
  * The checker resumes at +393 with the original arguments and digest buffer.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash (Restored)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t d r y : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- A checked digest return from the same selected transaction.
The short path starts its epilogue at the branch. The regular
path must separately connect the branch to its last service reply. -/
structure MethodDigest (flags : Script.Flags) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (ptr address : Word) (method : UInt8)
    (origin target u t d r y : State) : Prop where
  /-- The same invocation reached the linked hash decision. -/
  decision : MethodDecision flags tx i coin hash signature key ptr address method
    origin target u t d
  /-- The checked epilogue restores the original checker. -/
  restored : Restored permissions t r y
  /-- Only the writer area and digest change after the decision. -/
  changes : DigestChanges d.mem y.mem
  /-- The retained checker, active script and both input items survive. -/
  memory : let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    CheckerData hash signature key (Core.SequencePool.headers 4) ptr address y.mem true
  /-- The original caller still holds the conditional saved stack. -/
  caller : CheckCaller flags signature key origin y.mem
  /-- The original flag bits, return address and guard remain on the checker stack. -/
  saved : readLE y.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags ∧
    readLE y.mem (checkerSP + 216) 8 = coreAMD64EvalCheckSigBase + 716 ∧
    readLE y.mem (checkerSP + 152) 8 = readLE y.mem (0x6000 + 40) 8
  /-- The restored signature vector holds every byte before the method. -/
  shorter : Core.Output.Holds y.mem (y.regs 13) (Core.SequencePool.payload 4)
    (Core.SequencePool.payload 4 + word signature.length) signature.dropLast
  /-- The restored key pointer names the second unlocking push. -/
  keyBytes : ∀ j, ∀ hj : j < key.length, y.mem (y.regs 15 + word j) = key[j].toBitVec
  /-- The actual returned bytes are the independent digest of the selected input. -/
  digest : ShaReply.argument y.mem (y.regs 0) 32 =
    (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes

/-- The checker resumes immediately after its call with two argument
words still on the stack and the original local pointers restored. -/
theorem MethodDigest.checker
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y) :
    y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧ y.regs 4 = checkerSP - 16 ∧
    y.regs 0 = checkerSP + 48 ∧ y.regs 3 = Core.Legacy.checker ∧ y.regs 5 = checkerSP + 208 ∧
    y.regs 12 = checkerSP + 48 ∧ y.regs 13 = checkerSP + 16 ∧ y.regs 14 = scriptCode ∧
    y.regs 15 = checkerSP + 80 ∧ y.fsBase = 0x6000 ∧ y.directionFlag = false := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := h.decision.entry.reached.path
  obtain ⟨bx, bp, result, vec, script, pub⟩ := h.restored.kept
  obtain ⟨_, oldBP, obj, out, signatureAt, active, _⟩ := call.call.saved
  refine ⟨h.restored.link.trans call.call.stack.2.1, ?_,
    h.restored.result.trans call.call.buffers.1, bx.trans obj, bp.trans oldBP,
    result.trans out, vec.trans signatureAt,
    script.trans (active.trans (call.call.buffers.2.symm.trans call.args.1)),
    pub.trans call.args.2.1, h.restored.thread.1.trans call.args.2.2.2.1,
    h.restored.thread.2.trans call.args.2.2.2.2⟩
  rw [h.restored.top, call.call.stack.1]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
