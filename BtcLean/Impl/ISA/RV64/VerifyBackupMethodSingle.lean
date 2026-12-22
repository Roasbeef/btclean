import BtcLean.Impl.ISA.RV64.VerifyBackupMethodWeight
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyResume
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacySingle

/-!
  # The flagged RV64 checker resumes after a missing SINGLE output

  Keep the witness cursors installed while the checker selects the
  transaction and copies the fixed digest back into the method frame.

  Checked claims:
  * The same call takes the missing-output branch and returns the legacy digest.
  * The resumed signature test agrees with the legacy check before the witness rule.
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

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

/-- The checked SINGLE return supplies the original key, shortened signature and
legacy digest for the signature test, before the witness rule applies. -/
theorem MethodHash.single
    (request : MethodHash (supplied :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩)
      flags tx i coin hash signature.data key.data ptr address array first site v method q)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    letI : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    ∃ x, KeyHash.SinglePath tx.body i method q x ∧
      KeyHash.HashPost q x
        (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i method.toUInt32) ∧
      KeyHash.CheckerResumed hash signature.data key.data ptr address array first.regs v.regs
        (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i method.toUInt32) x ∧
      KeyHash.returnedTest x = Script.scriptCheck .none coins i tx := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨a, b, grant, copy, call⟩ := request.path
  obtain ⟨_, choice⟩ := call.chooseKeeping
    (fun h => keepsInstalled (m := image tx.body i coin) (empty := (tx.inputWitness i).isEmpty)
      h size) (Spend.TxLimits.of_weight weight member) selected size
  obtain ⟨x, route, post⟩ := call.singleFrom choice size single missing
  have start := post.resume call size good (seq.bounds signature (by simp)).2
  exact ⟨x, route, post, start,
    start.test ordered selected spent seq pk size same good request.last⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
