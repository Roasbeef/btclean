import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterDouble

/-!
  # The RV64 Core SIGHASH_ALL return for a selected spend

  The caller is the checker reached from the two original
  pushes. The linked stores and all admitted service responses
  determine the bytes returned at the checker's own result pointer.

  Checked claims:
  * All signing paths return the independent method-one digest.
  * Each continuation receives the original call and returned registers.
  * At least one execution reaches the checked return.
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


/-- The ordinary hash path starts with the original checker, writes
the complete preimage and continues from its actual double-hash return. -/
def HashThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (signature key : Script.Token) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  MessageThrough tx i coin input hash signature key size verdict fun entry s =>
    DigestThrough entry (message tx.body i hash signature.data) s fun out =>
      MessagePost entry out
        (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i 1) ∧ next entry out

/-- Every admitted sequence of service responses in the selected
method-one path returns the independent legacy digest to the checker. -/
theorem reachHash_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    HashThrough tx i coin input hash signature key size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachMessage_of_weight weight member ordered selected spent seq pk size same shape
    last).extend
  intro ptr address array r q v entry s hashCall _ pc live _
  have image := hashCall.memory.inputs.image
  apply (live.doubleHash image size hashCall.memory.inputs.guard hashCall.args pc
    (message_fits limits valid size)).extend
  intro out post _
  rw [Script.Sighash.legacy_eq_digest _ tx valid
    (fun h => False.elim ((by decide : ¬ Script.Sighash.isSingle (1 : UInt32)) h))]
  exact ⟨post, trivial⟩

/-- After every allowed response the continuation has the call
that selected this transaction and the return carrying its digest. -/
theorem HashThrough.extend (h : HashThrough tx i coin input hash signature key size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data
        ptr address array r q 1 v entry →
      SelectedHash tx i coin hash signature.data 1 entry →
      MessagePost entry out (Script.Sighash.legacy (Spend.keyHashCode hash signature.data)
        tx i 1) → P entry out → Q entry out) :
    HashThrough tx i coin input hash signature key size verdict Q := by
  apply MessageThrough.extend h
  intro ptr address array r q v entry s hashCall origin _ _ path
  apply path.extend
  rintro out _ ⟨post, result⟩
  exact ⟨post, step hashCall origin post result⟩

/-- A joint choice of admitted replies reaches the return to the
checker with the original signature and the independent digest. -/
theorem HashThrough.witness (h : HashThrough tx i coin input hash signature key size verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = verdict ∧ MessagePost entry out
        (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i 1) ∧ P entry out := by
  obtain ⟨entry, _, origin, test, _, _, path⟩ := MessageThrough.witness h
  obtain ⟨out, _, result⟩ := path.witness
  exact ⟨entry, out, origin, test, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
