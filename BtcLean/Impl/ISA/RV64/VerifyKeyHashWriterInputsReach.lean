import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptRow
import BtcLean.Impl.ISA.Core.LegacyRecordLength

/-!
  # The full RV64 Core SIGHASH_ALL input loop

  The weighted caller supplies the transaction and its selected
  input. The selected input splits the loop into two intervals.
  The predecessor interval ends at the selected outpoint. The suffix
  begins after the checked script and sequence calls.

  Checked claims:
  * Every allowed response reaches the next measured write in order.
  * Both empty intervals and a selected final row reach the output test.
  * The final cursor carries the exact modified input serialization.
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


/-- The selected script and every later row extend the already
reached count, predecessor interval and selected outpoint. -/
def InputsThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (signature key : Script.Token) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let count := tx.body.inputs.val.length
  let before := inputBytes tx.body i i hash signature.data size
  SelectedThrough tx i coin input hash signature key size verdict fun entry s =>
    ScriptThrough (pointBytes before input) (Spend.keyHashCode hash signature.data) input s
      fun t => RowsThrough tx.body i hash signature.data size (i + 1) (count - (i + 1)) t
        fun out => out.pc = coreRV64SignatureHashBase + 690 ∧
          InputCursor entry tx.body i count (inputBytes tx.body i count hash signature.data size)
            out ∧ next entry out

/-- Every selected method-one signature reaches the output branch
with all modified inputs in the original SHA stream. -/
theorem reachInputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    InputsThrough tx i coin input hash signature key size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  apply (reachSelectedPoint_of_weight weight member ordered selected spent seq pk size same shape
    last).extend
  intro ptr address array r q v entry s hashCall _ pc cursor _
  have source := scriptSource hashCall size
  apply (cursor.script size source limits selected pc).extend
  intro t atTail
  apply (atTail.walk (n := tx.body.inputs.val.length - (i + 1)) source.image source.guard limits
    selected (by omega) (by intros; omega)).extend
  rintro out ⟨exit, live⟩
  rw [Nat.add_sub_of_le valid] at exit live
  rw [ite_eq_right (Nat.lt_irrefl _)] at exit
  exact ⟨exit, live, trivial⟩

/-- Any continuation at the output test receives the original
signature call and the exact loop-exit state for every SHA reply. -/
theorem InputsThrough.extend
    (h : InputsThrough tx i coin input hash signature key size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data
        ptr address array r q 1 v entry →
      SelectedHash tx i coin hash signature.data 1 entry →
      out.pc = coreRV64SignatureHashBase + 690 →
      InputCursor entry tx.body i tx.body.inputs.val.length
        (inputBytes tx.body i tx.body.inputs.val.length hash signature.data size) out →
      P entry out → Q entry out) :
    InputsThrough tx i coin input hash signature key size verdict Q := by
  apply SelectedThrough.extend h
  intro ptr address array r q v entry s hashCall origin _ _ write
  apply ScriptThrough.extend write
  intro t rows
  apply rows.extend
  rintro out ⟨pc, live, answer⟩
  exact ⟨pc, live, step hashCall origin pc live answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
