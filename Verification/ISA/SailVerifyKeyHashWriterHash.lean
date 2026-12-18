import SailVerifyKeyHashWriterDigest

/-!
  # The paired regular legacy digest

  Checked claims:
  * After each pair of finalizers the measured x10 result
    agrees with the legacy signing digest. The checker test
    then equals the selected clear-flags verdict.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (outputCount)
open Core.Legacy (inputCount caller)
open BtcLean.Serialize


variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}
variable {coins : List Coin} {b : BtcLean.Block}
open Script.Sighash (isSingle)
variable {after : Continuation}

/-- The paired signing return supplies the same 32 bytes that the
checker reads through its own x10 register at +316. -/
def Result (tx : Tx) (i : Nat) (hash signature : List UInt8) (method : UInt8)
    (verdict : Bool) (entry out : State) : Prop :=
  let value := Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32
  Returned entry out ∧ Loaded permissions Images out.mem ∧
    MessagePost entry out value ∧ ShaReply.argument out.mem (out.regs 10) 32 = value.bytes ∧
    returnedTest out = verdict

/-- All returned states continue on the same measured caller
after the clear, both finalizers and the intervening write. -/
def ThroughHash (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (size : hash.length = 20)
    (verdict : Bool) (after : Continuation) : Prop :=
  ThroughMessage tx i coin input hash token key method size verdict
    fun ptr address array s t w entry atHash =>
      DigestThrough entry (Modes.message tx.body i hash token.data method) atHash fun out =>
        Returned atHash out ∧ Result tx i hash token.data method verdict entry out ∧
        after ptr address array s t w entry out

/-- A continuation may use the original caller and its paired
return with no restriction on the permitted SHA responses. -/
theorem enterHash (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (run : Modes.HashThrough tx i coin input hash token key method size verdict
      (fun entry out => returnedTest out = verdict ∧ next entry out))
    (step : ∀ {ptr address array s t w entry out},
      Origin tx i coin hash token.data key.data method verdict ptr address array s t w entry →
      Result tx i hash token.data method verdict entry out → next entry out →
      after ptr address array s t w entry out) :
    ThroughHash tx i coin input hash token key method size verdict after := by
  apply enterMessage (next := fun entry first =>
    DigestThrough entry (Modes.message tx.body i hash token.data method) first fun out =>
      MessagePost entry out
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32) ∧
      returnedTest out = verdict ∧ next entry out) seq run
  intro ptr address array s t w entry first origin path images cont
  apply digest images cont
  rintro out paired loaded _ ⟨post, test, more⟩
  have actual : Result tx i hash token.data method verdict entry out :=
    ⟨paired.prepend path, loaded, post, reads post, test⟩
  exact ⟨paired, actual, step origin actual more⟩

/-- Every regular signature on a matching weighted input leads
to the measured digest and independent test, before parsing. -/
theorem reachHash
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ThroughHash tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ _ _ _ _ _ _ _ => True) := by
  apply enterHash (next := fun _ _ => True) seq _ fun _ _ _ => trivial
  apply (Modes.reachLegacy_of_weight weight member ordered selected spent seq pk size same
    shape last regular).extend
  intro ptr address array r q v entry out call pc post test
  exact ⟨test, trivial⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.enterHash
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.reachHash

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
