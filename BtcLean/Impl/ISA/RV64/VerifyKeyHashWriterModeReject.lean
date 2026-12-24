import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeResumed
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPublicAll
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReject
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # RV64 regular signing with an unsuccessful parser

  After the actual digest return, a failed key parse or an
  empty signature before the method forces a false result.
  The caller still has to return through the measured checker
  and interpreter frames.

  Checked claims:
  * Each parser failure under these conditions returns a false verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
variable {tx : Tx} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {size : hash.length = 20} {verdict : Bool}
  {P Q : State → State → Prop}
open Core.Legacy (outputCount)
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z : State}
open BtcLean.Secp256k1
open VerifySequenceFixture (regs)
variable {encode : Point → Vector UInt8 64} {p final : State}

/-- The full signing path reaches a failed parse. Every reached
parser return continues through the checker, helper and interpreter. -/
def Rejects (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat) (input : TxIn)
    (coin : Coin) (hash : List UInt8) (token key : Script.Token)
    (method : UInt8) (verdict : Bool) : Prop :=
  let _ := caller tx i coin
  Spend.PushSequence input.scriptSig.code.val [token, key] ∧
    ∃ size : hash.length = 20,
      HashThrough tx i coin input hash token key method size verdict fun entry x =>
        returnedTest x = verdict ∧
        ∀ {ptr address array s t w},
          HashCaller tx i coin hash token.data key.data method ptr address array s t w entry →
          RejectsParse encode token.data key.data x ∧
          ∀ v p y, AtPubParse key.data x v p → PubFailed x v y →
            ∃ final, AfterVerifier hash token.data key.data ptr address array t w y
              verdict final

/-- With a matching recognized key, a failed key parse or an
empty signature before the method forces the independent verdict
and every ordinary public return to be false. -/
theorem reject_of_weight (encode : Point → Vector UInt8 64)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (bad : Spend.keyParses key.data = false ∨ token.data.dropLast = []) :
    Script.scriptCheck .none coins i tx = false ∧
      Rejects encode tx i input coin hash token key method
        (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  have failed : Spend.keyParses key.data = false ∨
      Spend.signatureParses token.data.dropLast = false :=
    bad.imp_right fun empty => by rw [empty]; rfl
  have verdict := Spend.scriptCheck_failedParse ordered selected spent seq pk size failed
  have run := reachLegacy_of_weight weight member ordered selected spent seq pk size
    same shape last regular
  refine ⟨verdict, seq, size, ?_⟩
  rw [verdict] at run ⊢
  apply run.extend
  intro _ _ _ _ _ _ entry x _ _ post test
  refine ⟨test, ?_⟩
  intro ptr address array s t w history
  obtain ⟨a, b, checker, grant, copy, call⟩ := history.path
  obtain ⟨pos, bound⟩ := seq.bounds token (by simp)
  have start := post.resume call size shape bound
  refine ⟨start.after.rejectParse encode size shape bound bad, ?_⟩
  intro v p y parsed back
  obtain ⟨u, z, release, ret, result⟩ := finishChecker parsed checker grant copy call
    post start size pos bound back.pc back.restored back.frame false back.result
  obtain ⟨final, exit⟩ := result.publicExit size history.headersAt history.space
  exact ⟨final, u, z, release, ret, result, exit⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
