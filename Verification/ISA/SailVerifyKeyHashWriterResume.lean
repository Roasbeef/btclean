import SailVerifyKeyHashWriterPublish

/-!
  # Using the same returned checker on every method

  Checked claims:
  * An admissible regular signing call supplies its paired
    caller and register result to the next verifier proof.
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

open Core.Legacy (caller)
open BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)

variable {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z entry : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {size : hash.length = 20} {after : Continuation}

/-- Every admitted hash response resumes the measured checker
on this weighted input. This rule imposes no parsing condition. -/
theorem resume
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (step : ∀ {ptr address array s t w entry out},
      Origin tx i coin hash token.data key.data method (Script.scriptCheck .none coins i tx)
        ptr address array s t w entry →
      Result tx i hash token.data method (Script.scriptCheck .none coins i tx) entry out →
      after ptr address array s t w entry out) :
    ThroughHash tx i coin input hash token key method size (Script.scriptCheck .none coins i tx)
      after := by
  apply enterHash (next := fun _ _ => True) seq _ fun history result _ => step history result
  apply (Modes.reachLegacy_of_weight weight member ordered selected spent seq pk size same
    shape last regular).extend
  intro ptr address array r q v entry out call pc post test
  exact ⟨test, trivial⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.resume

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
