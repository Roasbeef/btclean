import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyScratch

/-!
  # The ordinary signature digest returned to the x86-64 checker

    Every intermediate call and reply shares its reached state with
  the following stage. The fully linked epilogue starts at +1107
  after the two modeled SHA finalizations and the checked reset.

  Checked claims:
  * The restored operands and digest agree with the values from the original two pushes.
  * The independent functional check on those operands has the original Script verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

open Core.SequencePool (payload)

variable {choices : LegacyScratch} {sig pub : Script.Token} {coins : List Coin}
  {b : BtcLean.Block}

/-- The ordinary linked hash call with explicit service choices,
permitted memory changes and the actual final checker operands. -/
structure LegacyAllReturn (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash signature key : List UInt8) (size : hash.length = 20) (ptr address array : Word)
    (choices : LegacyScratch) (v u t d ctor back call s r y : State) : Prop where
  /-- The same checker entry reached the version reply at the selected input. -/
  version : VersionWritten tx i coin hash signature key ptr address array
    v u t d ctor back call choices.version s
  /-- Every later serializer and digest call flows into the return guard. -/
  path : ∃ start counted inputs outputs written,
    CountWritten tx i hash signature s start counted (choices.inputCount 0)
      (choices.inputCount 1) ∧
    InputsWritten tx.body i coin input hash signature size counted inputs choices.inputs
      choices.selected ∧
    OutputsWritten tx.body i coin hash signature size inputs outputs (choices.outputCount 0)
      (choices.outputCount 1) choices.outputs ∧
    TrailerWritten tx.body i coin hash signature size outputs written choices.lockTime
      choices.method ∧
    DigestWritten tx i coin hash signature written r choices.passes
  /-- The checked RET restores the original caller registers. -/
  restored : Restored permissions t r y
  /-- The epilogue does not modify the final digest or any other byte. -/
  same : y.mem = r.mem
  /-- All writes after dispatch respect the serializer and result bounds. -/
  changes : DigestChanges d.mem y.mem
  /-- The restored signature omits exactly its final method byte. -/
  shorter : Core.Output.Holds y.mem (y.regs 13) (payload 4)
    (payload 4 + word signature.length) signature.dropLast
  /-- The checker still sees the key supplied by the second push. -/
  keyBytes : ∀ j, ∀ hj : j < key.length, y.mem (y.regs 15 + word j) = key[j].toBitVec
  /-- The returned pointer names the independently defined 32-byte digest. -/
  digest : ShaReply.argument y.mem (y.regs 0) 32 =
    (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i 1).bytes

/-- The ordinary checker resumes with the original local pointers
and callee-saved registers at the actual SignatureHash continuation. -/
theorem LegacyAllReturn.checker
    (h : LegacyAllReturn tx i input coin hash signature key size ptr address array choices
      v u t d ctor back call s r y) :
    y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧ y.regs 4 = checkerSP - 16 ∧
    y.regs 0 = checkerSP + 48 ∧ y.regs 3 = Core.Legacy.checker ∧ y.regs 5 = checkerSP + 208 ∧
    y.regs 12 = checkerSP + 48 ∧ y.regs 13 = checkerSP + 16 ∧ y.regs 14 = scriptCode ∧
    y.regs 15 = checkerSP + 80 ∧ y.fsBase = 0x6000 ∧ y.directionFlag = false := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.version.decision.entry.reached.path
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

/-- The independently computed ECDSA test on these returned operands
agrees with the selected clear-flags Script verdict. -/
theorem LegacyAllReturn.agrees
    (h : LegacyAllReturn tx i input coin hash sig.data pub.data size ptr address array choices
      v u t d ctor back call s r y)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (same : Hash160.hash160 pub.data = hash) (shape : Spend.HasKeyShape pub.data) :
    returnedTest y = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  exact Core.Legacy.Readback.resultTest_eq ordered selected spent seq pk size same shape
    h.version.decision.entry.reached.last h.keyBytes h.shorter h.digest

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
