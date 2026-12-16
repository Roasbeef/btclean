import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputSite
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputsWitness

/-!
  # The RV64 signing path through the output count

  Each count return follows both script scans and the final input.
  Retain a continuation for every scratch choice so later writes
  use the actual machine state after that return.

  Checked claims:
  * Every eligible weighted method-one transaction reaches the count test.
  * A concrete return exists with all inputs and the output count.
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


/-- Every completed input stream reaches the ordinary output loop
with the exact CompactSize count appended by the linked helper. -/
def OutputCountThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (signature key : Script.Token) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let bytes := inputBytes tx.body i tx.body.inputs.val.length hash signature.data size
  InputsThrough tx i coin input hash signature key size verdict fun entry s =>
    ∃ call, CheckedTrace permissions s call ∧ OutputLive entry tx.body bytes call ∧
      CompactThrough bytes tx.body.outputs.val.length (coreRV64SignatureHashBase + 1126) call
        fun out => OutputLive entry tx.body (outputBytes tx.body i 0 hash signature.data size)
          out ∧ next entry out

/-- After all inputs, every permitted response reaches the output
test with the checked count in the stream and the count register. -/
theorem reachOutputCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    OutputCountThrough tx i coin input hash signature key size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  apply (reachInputs_of_weight weight member ordered selected spent seq pk size same shape
    last).extend
  intro ptr address array r q v entry s hashCall _ pc cursor _
  have image := hashCall.memory.inputs.image
  obtain ⟨call, run, live, ready⟩ :=
    cursor.outputSite pc image hashCall.memory.inputs.guard limits selected
  refine ⟨call, run, live, (ready.run (live.writes.image image) size).extend ?_⟩
  intro out post _
  exact ⟨live.countReturned valid post, trivial⟩

/-- A continuation sees the original signature call and the
complete output count for each possible count return. -/
theorem OutputCountThrough.extend
    (h : OutputCountThrough tx i coin input hash signature key size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data
        ptr address array r q 1 v entry →
      SelectedHash tx i coin hash signature.data 1 entry →
      out.pc = coreRV64SignatureHashBase + 1126 →
      OutputLive entry tx.body (outputBytes tx.body i 0 hash signature.data size) out →
      P entry out → Q entry out) :
    OutputCountThrough tx i coin input hash signature key size verdict Q := by
  apply InputsThrough.extend h
  rintro ptr address array r q v entry s hashCall origin _ _ ⟨call, run, live, counted⟩
  refine ⟨call, run, live, counted.extend ?_⟩
  rintro out post ⟨result, next⟩
  exact ⟨result, step hashCall origin post.pc result next⟩

/-- One sequence of permitted replies gives a concrete return at
the output test, retaining the selected call and checker result. -/
theorem OutputCountThrough.witness
    (h : OutputCountThrough tx i coin input hash signature key size verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = verdict ∧ out.pc = coreRV64SignatureHashBase + 1126 ∧
      OutputLive entry tx.body (outputBytes tx.body i 0 hash signature.data size) out ∧
      P entry out := by
  obtain ⟨entry, _, origin, test, _, _, _, _, _, counted⟩ := InputsThrough.witness h
  obtain ⟨out, post, live, answer⟩ := counted.witness
  exact ⟨entry, out, origin, test, post.pc, live, answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
