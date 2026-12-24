import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputSite

/-!
  # Both count links after the RV64 effective inputs

  A single continuation covers both the output decision and the
  direct return to the lock time after writing a zero count.

  Checked claims:
  * Each caller reaches the actual count request for its method.
  * Every response returns to the corresponding measured link.
  * The original hash call and the completed stream have a concrete witness.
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
open Core.Legacy (outputCount outputValue)
open Spend

/-- The actual linked CompactSize writer appends the effective
output count after every completed input path. -/
def OutputCountThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (token key : Script.Token) (method : UInt8) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let bytes := records tx.body i (inputCount tx.body method.toUInt32)
    method (Spend.LegacyInputs.keyHashScript hash token.data size)
  InputsThrough tx i coin input hash token key method size verdict fun entry s =>
    ∃ call, CheckedTrace permissions s call ∧ Sending entry tx.body i method bytes call ∧
      CompactThrough bytes (outputCount tx.body i method.toUInt32) (outputLink method) call
        fun out => Sending entry tx.body i method
          (outputs tx.body i 0 method
            (Spend.LegacyInputs.keyHashScript hash token.data size)) out ∧ next entry out

/-- Every permitted response reaches the effective output test
or the lock time with the checked count in the stream. -/
theorem reachOutputCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    OutputCountThrough tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  apply (reachInputs_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry s hashCall _ pc cursor _
  have image := hashCall.memory.inputs.image
  obtain ⟨call, run, live, ready⟩ :=
    cursor.outputSite pc image size hashCall.memory.inputs.guard limits
      (scriptSource hashCall size).held.1.bound selected regular
  refine ⟨call, run, live, (ready.run (live.writes.image image) size).extend ?_⟩
  intro out post _
  exact ⟨live.countReturned valid regular post, trivial⟩

/-- A continuation sees the original signature call and the
complete output count for each possible count return. -/
theorem OutputCountThrough.extend
    (h : OutputCountThrough tx i coin input hash token key method size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash token.data key.data
        ptr address array r q method v entry →
      SelectedHash tx i coin hash token.data method entry →
      out.pc = outputLink method →
      Sending entry tx.body i method
        (outputs tx.body i 0 method (Spend.LegacyInputs.keyHashScript hash token.data size)) out →
      P entry out → Q entry out) :
    OutputCountThrough tx i coin input hash token key method size verdict Q := by
  apply InputsThrough.extend h
  rintro ptr address array r q v entry s hashCall origin _ _ ⟨call, run, live, counted⟩
  refine ⟨call, run, live, counted.extend ?_⟩
  rintro out post ⟨result, next⟩
  exact ⟨result, step hashCall origin post.pc result next⟩

/-- One sequence of permitted replies gives a concrete return at
the selected site, retaining the selected call and checker result. -/
theorem OutputCountThrough.witness
    (h : OutputCountThrough tx i coin input hash token key method size verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = verdict ∧ out.pc = outputLink method ∧
      Sending entry tx.body i method
        (outputs tx.body i 0 method (Spend.LegacyInputs.keyHashScript hash token.data size)) out ∧
      P entry out := by
  obtain ⟨entry, _, origin, test, _, _, _, _, _, counted⟩ := InputsThrough.witness h
  obtain ⟨out, post, live, answer⟩ := counted.witness
  exact ⟨entry, out, origin, test, post.pc, live, answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
