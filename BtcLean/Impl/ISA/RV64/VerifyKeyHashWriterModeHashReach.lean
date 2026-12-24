import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeDouble

/-!
  # The regular RV64 signing caller receives its digest

  The selected checker enters the signing routine with the
  original method and returns through the same saved link.
  All admitted writer and finalizer responses stay on that path.

  Checked claims:
  * Every regular mode returns the independent digest.
  * A response sequence reaches the return with that digest.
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

/-- The ordinary hash path starts with the original checker, writes
the complete preimage and continues from its actual double-hash return. -/
def HashThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (token key : Script.Token) (method : UInt8)
    (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  MessageThrough tx i coin input hash token key method size verdict fun entry s =>
    DigestThrough entry (message tx.body i (Spend.keyHashCode hash token.data) method) s fun out =>
      MessagePost entry out
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32) ∧
        next entry out

/-- Every admitted sequence of service responses in the selected
regular path returns the independent legacy digest to the checker. -/
theorem reachHash_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    HashThrough tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachMessage_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry s hashCall _ pc live _
  have image := hashCall.memory.inputs.image
  have source := scriptSource hashCall size
  have fits := message_fits (signed := Spend.LegacyInputs.keyHashScript hash token.data size)
    limits source.held.1.bound source.tokens valid regular
  apply (live.doubleHash (script := keyHashScript hash) image source.size
    hashCall.memory.inputs.guard hashCall.args pc fits).extend
  intro out post _
  rw [Script.Sighash.legacy_eq_digest _ tx valid
    (fun h => Nat.lt_of_not_ge fun le => regular ⟨h, le⟩)]
  exact ⟨post, trivial⟩

/-- After every allowed response the continuation has the call
that selected this transaction and the return carrying its digest. -/
theorem HashThrough.extend (h : HashThrough tx i coin input hash token key method size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash token.data key.data
        ptr address array r q method v entry →
      SelectedHash tx i coin hash token.data method entry →
      MessagePost entry out (Script.Sighash.legacy (Spend.keyHashCode hash token.data)
        tx i method.toUInt32) → P entry out → Q entry out) :
    HashThrough tx i coin input hash token key method size verdict Q := by
  apply MessageThrough.extend h
  intro ptr address array r q v entry s hashCall origin _ _ path
  apply path.extend
  rintro out _ ⟨post, result⟩
  exact ⟨post, step hashCall origin post result⟩

/-- A joint choice of admitted replies reaches the return to the
checker with the original token and the independent digest. -/
theorem HashThrough.witness (h : HashThrough tx i coin input hash token key method size verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = verdict ∧ MessagePost entry out
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32) ∧
      P entry out := by
  obtain ⟨entry, _, origin, test, _, _, path⟩ := MessageThrough.witness h
  obtain ⟨out, _, result⟩ := path.witness
  exact ⟨entry, out, origin, test, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
