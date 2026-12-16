import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterWitness
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountReady

/-!
  # From the selected P2PKH input to the RV64 input loop

  Start with the same transaction, input number and coin used for
  the public check. Every service response continues through the
  count encoder on that same execution.

  Checked claims:
  * Every selected input taking the ordinary branch reaches +274.
  * Any further proof at that point can extend this execution.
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

/-- A matching P2PKH spend reaches the actual input loop with the
version and effective input count already in the SHA receiver. -/
def CountThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (signature key : Script.Token) (method : UInt8)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  VersionThrough tx i coin input hash signature key method verdict fun entry s =>
    ∃ call, CountSite tx.body i method entry s call ∧
      CompactThrough (Codec.encode tx.body.version) (inputCount tx.body method.toUInt32)
        (countLink method) call fun back =>
        ∃ out, CheckedTrace permissions back out ∧ AtInputs tx.body i method entry out ∧
          next entry out

/-- Every weighted ordinary spend in the matching class reaches the
input loop for every admitted response to every preceding call. -/
theorem reachCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    CountThrough tx i coin input hash signature key method (Script.scriptCheck .none coins i tx)
      (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  apply (reachVersion_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry s hashCall _ atCount _
  have image := hashCall.memory.inputs.image
  have guard := hashCall.memory.inputs.guard
  obtain ⟨call, site⟩ := atCount.call image guard size limits selected
  refine ⟨call, site, (site.call.run (site.live.writes.image image) size).extend ?_⟩
  intro back post _
  obtain ⟨out, path, result⟩ := site.resume image size limits valid post
  exact ⟨out, path, result, trivial⟩

/-- A continuation from the input loop preserves the prefix and
handles every previous scratch choice and volatile register state. -/
theorem CountThrough.extend
    (h : CountThrough tx i coin input hash signature key method verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data
        ptr address array r q method v entry →
      SelectedHash tx i coin hash signature.data method entry →
      AtInputs tx.body i method entry out → P entry out → Q entry out) :
    CountThrough tx i coin input hash signature key method verdict Q := by
  apply VersionThrough.extend h
  rintro ptr address array r q v entry s hashCall origin _ ⟨call, site, paths⟩
  refine ⟨call, site, paths.extend ?_⟩
  rintro back _ ⟨out, run, live, answer⟩
  exact ⟨out, run, live, step hashCall origin live answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
