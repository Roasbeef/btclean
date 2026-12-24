import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeTrailerFields

/-!
  # The entire regular RV64 signing preimage

  The mode at the original checker controls both vectors. The
  last word uses its full value, including ANYONECANPAY.

  Checked claims:
  * Every admitted response sequence reaches +740 with the exact preimage.
  * A response path reaches that site for the same selected caller.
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

/-- The complete byte sequence for this regular signing call. -/
def message (body : TxBody) (i : Nat) (code : List UInt8) (method : UInt8) : List UInt8 :=
  Script.Sighash.legacyPreimage code body i method.toUInt32

/-- The last output leads to two measured writes. All their returns
must reach the digest setup with this exact signing preimage. -/
def MessageThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (token key : Script.Token) (method : UInt8)
    (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let prefixBytes := outputs tx.body i (outputCount tx.body i method.toUInt32) method
    (Spend.LegacyInputs.keyHashScript hash token.data size)
  OutputsThrough tx i coin input hash token key method size verdict fun entry s =>
    WriteThrough prefixBytes (Codec.encode tx.body.lockTime) (coreRV64SignatureHashBase + 726)
      s fun back =>
        WriteThrough (prefixBytes ++ Codec.encode tx.body.lockTime) (Codec.encode method.toUInt32)
          (coreRV64SignatureHashBase + 740) back fun out =>
            out.pc = coreRV64SignatureHashBase + 740 ∧
            Sending entry tx.body i method
              (message tx.body i (Spend.keyHashCode hash token.data) method) out ∧
              next entry out

/-- Every permitted execution through the regular writes reaches
the digest setup with the independent preimage in the receiver. -/
theorem reachMessage_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    MessageThrough tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have bound :
      (outputs tx.body i (outputCount tx.body i method.toUInt32) method
        (Spend.LegacyInputs.keyHashScript hash token.data size)).length ≤ 2 ^ 24 :=
    Spend.SerializerOutputs.bound limits size _
  apply (reachOutputs_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry s hashCall _ pc live _
  have image := hashCall.memory.inputs.image
  have mode : entry.regs 14 = word method.toNat := hashCall.args.2.2.2.2.2.2.1
  apply (live.lockTime image size limits selected pc (by omega)).extend
  rintro back ⟨link, after⟩
  have lock : (Codec.encode tx.body.lockTime).length = 4 := encodeBitVecLE_length _ _
  apply (after.tag image size mode link (by rw [List.length_append, lock]; omega)).extend
  rintro out ⟨target, result⟩
  have complete := Core.Legacy.output_complete (sig := token.data) valid regular size
  dsimp only at complete
  rw [outputs, complete] at result
  exact ⟨target, result, trivial⟩

/-- Each continuation receives the selected caller and the full
SHA stream just before the linked hash destination setup. -/
theorem MessageThrough.extend
    (h : MessageThrough tx i coin input hash token key method size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash token.data key.data
        ptr address array r q method v entry →
      SelectedHash tx i coin hash token.data method entry →
      out.pc = coreRV64SignatureHashBase + 740 →
      Sending entry tx.body i method
        (message tx.body i (Spend.keyHashCode hash token.data) method) out →
      P entry out → Q entry out) :
    MessageThrough tx i coin input hash token key method size verdict Q := by
  apply OutputsThrough.extend h
  intro ptr address array r q v entry s hashCall origin _ _ locked
  apply locked.extend
  intro back tagged
  apply tagged.extend
  rintro out ⟨pc, live, result⟩
  exact ⟨pc, live, step hashCall origin pc live result⟩

/-- Some sequence of permitted replies reaches +740 with the
complete signing preimage and the original independent verdict. -/
theorem MessageThrough.witness
    (h : MessageThrough tx i coin input hash token key method size verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = verdict ∧ out.pc = coreRV64SignatureHashBase + 740 ∧
      Sending entry tx.body i method
        (message tx.body i (Spend.keyHashCode hash token.data) method) out ∧
      P entry out := by
  obtain ⟨entry, _, origin, test, _, _, locked⟩ := OutputsThrough.witness h
  obtain ⟨_, _, _, _, _, tagged⟩ := locked.witness
  obtain ⟨_, out, _, _, _, result⟩ := tagged.witness
  exact ⟨entry, out, origin, test, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
