import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterTrailerFields

/-!
  # The full SIGHASH_ALL message in RV64 Core

  The output loop supplies the signing prefix. The next two
  linked calls submit lock time and method in order, before the
  digest destination is cleared. The same entry and SHA receiver
  persist across all calls and all permitted service replies.

  Checked claims:
  * Every response sequence reaches the digest setup at +740.
  * The receiver contains the independently defined preimage.
  * A concrete execution to that point exists for each selected call.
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


/-- The complete byte sequence for this method-one signing call. -/
def message (body : TxBody) (i : Nat) (hash signature : List UInt8) : List UInt8 :=
  Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1

/-- The last output leads to two measured writes. All their returns
must reach the digest setup with this exact signing preimage. -/
def MessageThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (signature key : Script.Token) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let prefixBytes := outputBytes tx.body i tx.body.outputs.val.length hash signature.data size
  OutputsThrough tx i coin input hash signature key size verdict fun entry s =>
    WriteThrough prefixBytes (Codec.encode tx.body.lockTime) (coreRV64SignatureHashBase + 726)
      s fun back =>
        WriteThrough (prefixBytes ++ Codec.encode tx.body.lockTime) (Codec.encode (1 : UInt32))
          (coreRV64SignatureHashBase + 740) back fun out =>
            out.pc = coreRV64SignatureHashBase + 740 ∧
            OutputLive entry tx.body (message tx.body i hash signature.data) out ∧ next entry out

/-- Every permitted execution through the method-one writes reaches
the digest setup with the independent preimage in the receiver. -/
theorem reachMessage_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    MessageThrough tx i coin input hash signature key size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have bound :
      (outputBytes tx.body i tx.body.outputs.val.length hash signature.data size).length ≤ 2 ^ 24 :=
    Spend.SerializerOutputs.bound limits size _
  apply (reachOutputs_of_weight weight member ordered selected spent seq pk size same shape
    last).extend
  intro ptr address array r q v entry s hashCall _ pc live _
  have image := hashCall.memory.inputs.image
  have mode : entry.regs 14 = 1 := hashCall.args.2.2.2.2.2.2.1
  apply (live.lockTime image size limits selected pc (by omega)).extend
  rintro back ⟨link, after⟩
  have lock : (Codec.encode tx.body.lockTime).length = 4 := encodeBitVecLE_length _ _
  apply (after.method image size mode link (by rw [List.length_append, lock]; omega)).extend
  rintro out ⟨target, result⟩
  have complete := Core.Legacy.outputs_complete (sig := signature.data) valid size
  dsimp only at complete
  rw [outputBytes, complete] at result
  exact ⟨target, result, trivial⟩

/-- Each continuation receives the selected caller and the full
SHA stream just before the linked hash destination setup. -/
theorem MessageThrough.extend
    (h : MessageThrough tx i coin input hash signature key size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data
        ptr address array r q 1 v entry →
      SelectedHash tx i coin hash signature.data 1 entry →
      out.pc = coreRV64SignatureHashBase + 740 →
      OutputLive entry tx.body (message tx.body i hash signature.data) out →
      P entry out → Q entry out) :
    MessageThrough tx i coin input hash signature key size verdict Q := by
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
    (h : MessageThrough tx i coin input hash signature key size verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = verdict ∧ out.pc = coreRV64SignatureHashBase + 740 ∧
      OutputLive entry tx.body (message tx.body i hash signature.data) out ∧ P entry out := by
  obtain ⟨entry, _, origin, test, _, _, locked⟩ := OutputsThrough.witness h
  obtain ⟨_, _, _, _, _, tagged⟩ := locked.witness
  obtain ⟨_, out, _, _, _, result⟩ := tagged.witness
  exact ⟨entry, out, origin, test, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
