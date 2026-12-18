import SailVerifyKeyHashWriterTrailer

/-!
  # The paired regular signing preimage

  Checked claims:
  * Every original admitted response reaches both vector
    boundaries and the measured receiver at +740, including
    the high bit of the selected method.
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

/-- Every response to the paired input prefix continues with the
effective outputs, then the lock time and full method word. -/
def ThroughMessage (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (size : hash.length = 20)
    (verdict : Bool) (after : Continuation) : Prop :=
  ThroughInputs tx i coin input hash token key method size verdict
    fun ptr address array s t w entry atOutputs =>
      Outputs tx i hash token.data method size entry atOutputs fun atLock =>
        Paired entry atLock ∧ Loaded permissions Images atLock.mem ∧
        Trailer tx i hash token.data method size entry atLock fun out =>
          Paired entry out ∧ Loaded permissions Images out.mem ∧
          after ptr address array s t w entry out

/-- A checked regular signing call admits a paired continuation
at its final four-byte write for every original reply. -/
theorem enterMessage (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (run : Modes.MessageThrough tx i coin input hash token key method size verdict next)
    (step : ∀ {ptr address array s t w entry out},
      Origin tx i coin hash token.data key.data method verdict ptr address array s t w entry →
      Paired entry out → Loaded permissions Images out.mem → next entry out →
      after ptr address array s t w entry out) :
    ThroughMessage tx i coin input hash token key method size verdict after := by
  apply enter (next := fun entry first => Outputs tx i hash token.data method size entry first
    fun lock => Trailer tx i hash token.data method size entry lock (next entry)) seq run
  intro ptr address array s t w entry first origin path images cont
  apply Outputs.paired images cont
  intro lock rows kept tail
  have written := path.trans rows
  refine ⟨written, kept, ?_⟩
  apply Trailer.paired kept tail
  intro out trailer loaded more
  have entire := written.trans trailer
  exact ⟨entire, loaded, step origin entire loaded more⟩

/-- The selected weighted caller reaches the independent message
under every regular method before any signature parser assumption. -/
theorem reachMessage
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ThroughMessage tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ _ _ _ _ _ _ _ => True) :=
  enterMessage seq (Modes.reachMessage_of_weight weight member ordered selected spent seq pk
    size same shape last regular) fun _ _ _ _ => trivial

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.enterMessage
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.reachMessage

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
