import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeWalk
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeIsolated

/-!
  # All RV64 signing inputs under the original method

  The effective vector combines the selected row and the
  remaining rows in their actual order under every sequence mode.

  Checked claims:
  * All regular cases reach the output test with the measured prefix.
  * The continuation receives the original hash call and reached cursor.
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

/-- The original call and input count lead to a complete measured
vector for each response at each write site. -/
def InputsThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (token key : Script.Token) (method : UInt8) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let n := inputCount tx.body method.toUInt32
  CountThrough tx i coin input hash token key method verdict fun entry out =>
    ∃ start, CheckedTrace permissions out start ∧ start.pc = coreRV64SignatureHashBase + 312 ∧
      Rows tx.body i method
        (Spend.LegacyInputs.keyHashScript hash token.data size) 0 n start fun t =>
        t.pc = coreRV64SignatureHashBase + 690 ∧
        Cursor entry tx.body i n method
          (records tx.body i n method (Spend.LegacyInputs.keyHashScript hash token.data size)) t ∧
        next entry t

/-- The effective input loop reaches the output test for every
regular mode and every admitted sequence of SHA responses. -/
theorem reachInputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    InputsThrough tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachCount_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry out hashCall _ ready _
  obtain ⟨start, path, pc, rows⟩ := writeInputs
    (signed := Spend.LegacyInputs.keyHashScript hash token.data size) ready
    (scriptSource hashCall size) limits selected
  refine ⟨start, path, pc, rows.extend ?_⟩
  rintro t ⟨exit, live⟩
  exact ⟨exit, live, trivial⟩

/-- The continuation at the output decision receives the measured
cursor together with its originating hash call. -/
theorem InputsThrough.extend
    (h : InputsThrough tx i coin input hash token key method size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash token.data key.data
        ptr address array r q method v entry →
      SelectedHash tx i coin hash token.data method entry →
      out.pc = coreRV64SignatureHashBase + 690 →
      Cursor entry tx.body i (inputCount tx.body method.toUInt32) method
        (records tx.body i (inputCount tx.body method.toUInt32) method
          (Spend.LegacyInputs.keyHashScript hash token.data size)) out →
      P entry out → Q entry out) :
    InputsThrough tx i coin input hash token key method size verdict Q := by
  apply CountThrough.extend h
  rintro ptr address array r q v entry out hashCall origin _ ⟨start, path, pc, rows⟩
  refine ⟨start, path, pc, rows.extend ?_⟩
  rintro t ⟨exit, live, result⟩
  exact ⟨exit, live, step hashCall origin exit live result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
