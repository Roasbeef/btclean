import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultSelect

/-!
  # Selecting the empty result after a malformed key

  A matching commitment with a malformed key supplies both the zero
  byte and the two live operand vectors to the checked interpreter.

  Checked claims:
  * The interpreter reaches the false vector after the two deletes.
  * This continuation has a witness for every admitted input.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The complete execution from the checker to the selected false
vector. Both sized delete requests and their responses are retained. -/
structure FalseSelected (hash signature key : List UInt8) (ptr address array : Word)
    (s w : State) : Prop where
  /-- The false byte comes from the original key rejection. -/
  path : ∃ t u v x, BadKey hash signature key ptr address array s t u ∧
    HelperReturned false t u v ∧ AtResult hash signature key ptr address array false v ∧
    OperandsReleased signature key ptr address array v x ∧ CheckedTrace permissions x w ∧
    DepthRegs x.regs w.regs ∧ w.mem = x.mem
  /-- The interpreter took the branch with an available slot. -/
  pc : w.pc = coreRV64EvalScriptBase + 7474
  /-- The destination is the original first slot. -/
  slot : w.regs 25 = array
  /-- The source is the linked empty vector. -/
  source : w.regs 26 = booleanVector false
  /-- The actual byte is still false. -/
  zero : w.regs 8 = 0

/-- After a malformed matching key the caller releases both operands
and selects the linked empty vector from the actual decision byte. -/
theorem reachFalseSelected {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ w,
        FalseSelected hash signature.data key.data ptr address array s w) := by
  apply (reachFalseResult seq pk size matchKey bad).extend
  rintro ptr address array s _ ⟨t, u, v, failed, returned, result⟩
  obtain ⟨x, released⟩ := result.consume size
  obtain ⟨w, steps, pc, slot, source, bit, keep, same⟩ := released.select result size
  exact ⟨w, ⟨t, u, v, x, failed, returned, result, released, steps, keep, same⟩,
    pc, slot, source, bit⟩

/-- Every matching malformed pair admits an execution through both
sized deletes and the checked load of the false vector address. -/
theorem existsFalseSelected {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    ∃ ptr address array s w,
      FalseSelected hash signature.data key.data ptr address array s w :=
  (reachFalseSelected seq pk size matchKey bad).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
