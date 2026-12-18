import SailVerifyKeyHashWriterOrigin

/-!
  # Pairing every selected input write

  Checked claims:
  * At +690 every allowed response leaves the same selected
    transaction, exact input prefix and checked hash caller.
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

open Core.Legacy (inputCount caller)
open BtcLean.Serialize


variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}
variable {coins : List Coin} {b : BtcLean.Block}
variable {after : Continuation}

/-- The paired caller and the path from the original hash entry
may be used at the end of every effective input prefix. -/
theorem enter (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (run : Modes.InputsThrough tx i coin input hash token key method size verdict next)
    (step : ∀ {ptr address array s t w entry out},
      Origin tx i coin hash token.data key.data method verdict ptr address array s t w entry →
      Paired entry out → Loaded permissions Images out.mem → next entry out →
      after ptr address array s t w entry out) :
    ThroughInputs tx i coin input hash token key method size verdict after := by
  let supplied := caller tx i coin
  apply (liftHandler size (start seq run)).extend
  rintro ptr address array prior s here ⟨t, w, entry, last, history, chosen, test, rest⟩
  obtain ⟨a, b, checker, grant, copy, call⟩ := history.path
  have origin : Origin tx i coin hash token.data key.data method verdict ptr address array
      s t w entry :=
    ⟨last, history, chosen, test, a, b, hashSite here.2.2.2 checker grant copy call⟩
  exact ⟨t, w, entry, origin, Prefix.paired origin.images rest fun _ path images more =>
    ⟨path, images, step origin path images more⟩⟩

/-- Every regular method on a matching weighted input pairs
through its effective input vector and reaches the output test. -/
theorem reachInputs
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ThroughInputs tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ _ _ _ _ _ _ _ => True) :=
  enter seq (Modes.reachInputs_of_weight weight member ordered selected spent seq pk
    size same shape last regular) fun _ _ _ _ => trivial

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.enter
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.reachInputs

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
