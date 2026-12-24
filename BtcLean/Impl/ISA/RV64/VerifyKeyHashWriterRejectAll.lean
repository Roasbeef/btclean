import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPublicAll
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReject
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # A parser rejection after an ordinary RV64 signing return

  An invalid SEC1 key of recognized shape fails at the key parser.
  If only the signing method is present, a valid key instead reaches
  the DER initializer. Both branches must release the same signature
  allocation and return false to the original VerifyScript caller.

  Checked claims:
  * The selected Script check rejects in either case.
  * Each admitted response reaches the public false return.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {size : hash.length = 20}
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z entry : State}

open BtcLean.Secp256k1
open Core.SecpParse (Faithful Pair32)
open VerifySequenceFixture (regs)
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8} {p n o final : State}

/-- The full signing path reaches a failed parse. Every reached
parser return continues through the checker, helper and interpreter. -/
def RejectsAll (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat) (input : TxIn)
    (coin : Coin) (hash : List UInt8) (signature key : Script.Token) (verdict : Bool) : Prop :=
  let _ := caller tx i coin
  Spend.PushSequence input.scriptSig.code.val [signature, key] ∧
    ∃ size : hash.length = 20,
      HashThrough tx i coin input hash signature key size verdict fun entry x =>
        returnedTest x = verdict ∧
        ∀ {ptr address array s t w},
          HashCaller tx i coin hash signature.data key.data ptr address array s t w entry →
          RejectsParse encode signature.data key.data x ∧
          ∀ v p y, AtPubParse key.data x v p → PubFailed x v y →
            ∃ final, AfterVerifier hash signature.data key.data ptr address array t w y
              verdict final

/-- With a matching recognized key, a failed key parse or an
empty signature before the method forces the independent verdict
and every ordinary public return to be false. -/
theorem rejectAll_of_weight (encode : Point → Vector UInt8 64)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1)
    (bad : Spend.keyParses key.data = false ∨ signature.data.dropLast = []) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectsAll encode tx i input coin hash signature key
        (Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  have failed : Spend.keyParses key.data = false ∨
      Spend.signatureParses signature.data.dropLast = false :=
    bad.imp_right fun empty => by rw [empty]; rfl
  have verdict := Spend.scriptCheck_failedParse ordered selected spent seq pk size failed
  have run := reachLegacyAll_of_weight weight member ordered selected spent seq pk size
    same shape last
  refine ⟨verdict, seq, size, ?_⟩
  rw [verdict] at run ⊢
  apply run.extend
  intro _ _ _ _ _ _ entry x _ _ post test
  refine ⟨test, ?_⟩
  intro ptr address array s t w history
  obtain ⟨a, b, checker, grant, copy, call⟩ := history.path
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  have start := post.resume call size shape bound
  refine ⟨start.after.rejectParse encode size shape bound bad, ?_⟩
  intro v p y parsed back
  obtain ⟨u, z, release, ret, result⟩ := finishChecker parsed checker grant copy call
    post start size pos bound back.pc back.restored back.frame false back.result
  obtain ⟨final, exit⟩ := result.publicExit size history.headersAt history.space
  exact ⟨final, u, z, release, ret, result, exit⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
