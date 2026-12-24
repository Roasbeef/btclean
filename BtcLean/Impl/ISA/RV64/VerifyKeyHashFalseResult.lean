import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultState

/-!
  # A malformed key delivers a false result to EvalScript

  The two checker tests are complete, and EvalChecksig has returned.
  The next instructions release the two operands and construct the
  Script Boolean on the stack.

  Checked claims:
  * Every matching malformed key leaves a false byte at the CHECKSIG continuation.
  * The complete path to the interpreter return site has a witness.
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

/-- A malformed matching key returns through both calls. EvalScript
resumes with false in its local byte and success in the status register. -/
theorem reachFalseResult {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t u v,
        BadKey hash signature.data key.data ptr address array s t u ∧
        HelperReturned false t u v ∧
        AtResult hash signature.data key.data ptr address array false v) := by
  apply (reachBadKey seq pk size matchKey bad).extend
  rintro ptr address array s _ ⟨t, u, failed⟩
  have bound := (seq.bounds signature (by simp)).2
  obtain ⟨call, frame, _⟩ := failed.preserved bound
  obtain ⟨v, ret⟩ := failed.finish size bound
  exact ⟨t, u, v, failed, ret, ret.resume call (seq.bounds key (by simp)).1 frame failed.memory⟩

/-- Each matching malformed input has an execution returning false
to the interpreter, with both arguments still present. -/
theorem existsFalseResult {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    ∃ ptr address array s t u v,
      BadKey hash signature.data key.data ptr address array s t u ∧
      HelperReturned false t u v ∧
      AtResult hash signature.data key.data ptr address array false v :=
  (reachFalseResult seq pk size matchKey bad).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
