import BtcLean.Impl.ISA.Core.LegacyResult
import BtcLean.Impl.ISA.X86.EvalLegacyReturnOne
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyOne

/-!
  # A checked x86-64 SignatureHash return to the selected checker

  Both legacy paths restore the caller's registers and provide
  every digest byte at the returned pointer. The short branch can
  compose both checked traces directly. Ordinary hashing supplies
  the reached epilogue separately after the modeled SHA replies.
  The common functional test reads all operands at the return.

  Checked claims:
  * On the short branch both traces compose to a finite return to checker +393.
  * Both layouts restore the original operands and caller registers.
  * The expected test on the returned operands equals the clear-flags
    Script verdict. Executing ECDSA still requires a separate trace.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open Core.Legacy.Readback (resultTest)
open Eval.LegacyHash (Restored oneStore oneStore_frame)

variable {y : State}

/-- The exact state returned by a checked legacy hash call, including
the checker operands and the digest addressed by RAX. The short
branch starts its checked return at the decision itself. After SHA
services the serializer trace separately supplies the epilogue. -/
structure LegacyHashReturn (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (ptr address array : Word) (method : UInt8) (v u t d y : State)
    (epilogue : Option State := none) : Prop where
  /-- The same selected input reached the linked hash choice. -/
  decision : LegacyDecision tx i coin hash signature key ptr address array method v u t d
  /-- The checked return restores the caller's original ABI values. -/
  restored : Restored permissions t (epilogue.getD d) y
  /-- Only serialization can change memory below the caller's digest. -/
  writes : match epilogue with
    | none => Scan.Framed d.mem y.mem (checkerSP + 48) 32
    | some _ => ∀ a k, DisjointRead 0x26058 4944 a k → DisjointRead (checkerSP + 48) 32 a k →
        readLE y.mem a k = readLE d.mem a k
  /-- The original checker, stack and processed script survive. -/
  memory : letI := Core.Legacy.caller tx i coin
           CheckerData hash signature key array ptr address y.mem epilogue.isSome
  /-- The restored signature vector holds all bytes before the method. -/
  shorter : Core.Output.Holds y.mem (y.regs 13) (payload 4)
    (payload 4 + word signature.length) signature.dropLast
  /-- The restored key pointer names the actual second push. -/
  keyBytes : ∀ j, ∀ hj : j < key.length, y.mem (y.regs 15 + word j) = key[j].toBitVec
  /-- The actual thirty-two bytes returned in memory form the independent digest. -/
  digest : ShaReply.argument y.mem (y.regs 0) 32 =
    (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes

/-- The checked prefix and checked return suffix meet at the very
same choice state. Together they return from the pinned hash entry. -/
theorem LegacyHashReturn.returns
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y) :
    t.pc = coreAMD64SignatureHashBase ∧ Returns permissions t (· = y) :=
  ⟨h.decision.entry.pc, Returns.prepend h.decision.choice.path h.restored.path⟩

/-- The checker resumes immediately after its call with two argument
words still on the stack and the original local pointers restored. -/
theorem LegacyHashReturn.checker {epilogue : Option State}
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue) :
    y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧ y.regs 4 = checkerSP - 16 ∧
    y.regs 0 = checkerSP + 48 ∧ y.regs 3 = Core.Legacy.checker ∧ y.regs 5 = checkerSP + 208 ∧
    y.regs 12 = checkerSP + 48 ∧ y.regs 13 = checkerSP + 16 ∧ y.regs 14 = scriptCode ∧
    y.regs 15 = checkerSP + 80 ∧ y.fsBase = 0x6000 ∧ y.directionFlag = false := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.decision.entry.reached.path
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

/-- Read the expected verification test at the checker's actual
return point from the restored key, vector and digest pointers. -/
def returnedTest (y : State) : Bool := resultTest y.mem (y.regs 15) (y.regs 13) (y.regs 0)

/-- The functional ECDSA test uses the actual returned bytes and
agrees with the selected clear-flags P2PKH verdict. -/
theorem LegacyHashReturn.agrees {epilogue : Option State}
    {coins : List Coin} {signature key : Script.Token}
    (h : LegacyHashReturn tx i coin hash signature.data key.data ptr address array method
      v u t d y epilogue)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) :
    returnedTest y = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  exact Core.Legacy.Readback.resultTest_eq ordered selected spent seq pk size same shape
    h.decision.entry.reached.last h.keyBytes h.shorter h.digest

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
