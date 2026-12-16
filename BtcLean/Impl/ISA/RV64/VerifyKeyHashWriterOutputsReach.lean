import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputRows
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputReach

/-!
  # From an RV64 signing call to the end of all outputs

  The linked count call and every subsequent response feed the
  next instruction in SignatureHash. Empty and nonempty vectors
  reach the same lock-time load with the complete output prefix.

  Checked claims:
  * Every weighted method-one call in scope reaches the lock-time load.
  * All output rows contribute their exact wire bytes.
  * Some execution reaches that load with the original checker operands.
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


/-- The output-count response and the initial test lead to as many
complete row calls as there are outputs and then to lock time. -/
def OutputsThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (signature key : Script.Token) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  OutputCountThrough tx i coin input hash signature key size verdict fun entry s =>
    ∃ first, CheckedTrace permissions s first ∧
      OutputRows tx.body i hash signature.data size 0 tx.body.outputs.val.length first fun out =>
        out.pc = coreRV64SignatureHashBase + 710 ∧
        OutputLive entry tx.body
          (outputBytes tx.body i tx.body.outputs.val.length hash signature.data size) out ∧
        next entry out

/-- From the selected method-one checker, every permitted sequence
of writes reaches the lock-time load after all original outputs. -/
theorem reachOutputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    OutputsThrough tx i coin input hash signature key size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachOutputCount_of_weight weight member ordered selected spent seq pk size same shape
    last).extend
  intro ptr address array r q v entry s hashCall _ pc live _
  have image := hashCall.memory.inputs.image
  obtain ⟨first, path, pos, start⟩ := live.first image size limits pc
  have rows : AtOutput entry tx.body 0 (outputBytes tx.body i 0 hash signature.data size)
      first := ⟨pos, start⟩
  have run := rows.walk image hashCall.memory.inputs.guard limits selected
    (n := tx.body.outputs.val.length) (by omega)
  rw [Nat.zero_add] at run
  refine ⟨first, path, run.extend ?_⟩
  rintro out ⟨⟨atEnd, _⟩, after⟩
  rw [ite_eq_right (Nat.lt_irrefl _)] at atEnd
  exact ⟨atEnd, after, trivial⟩

/-- Each continuation receives the same original checker, the
actual lock-time instruction and the full signing prefix so far. -/
theorem OutputsThrough.extend
    (h : OutputsThrough tx i coin input hash signature key size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data
        ptr address array r q 1 v entry →
      SelectedHash tx i coin hash signature.data 1 entry →
      out.pc = coreRV64SignatureHashBase + 710 →
      OutputLive entry tx.body
        (outputBytes tx.body i tx.body.outputs.val.length hash signature.data size) out →
      P entry out → Q entry out) :
    OutputsThrough tx i coin input hash signature key size verdict Q := by
  apply OutputCountThrough.extend h
  rintro ptr address array r q v entry s hashCall origin _ _ ⟨first, path, run⟩
  refine ⟨first, path, run.extend ?_⟩
  rintro out ⟨pc, live, result⟩
  exact ⟨pc, live, step hashCall origin pc live result⟩

/-- Some permitted execution reaches lock time with the selected
checker and the original verdict on its operands. -/
theorem OutputsThrough.witness
    (h : OutputsThrough tx i coin input hash signature key size verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = verdict ∧ out.pc = coreRV64SignatureHashBase + 710 ∧
      OutputLive entry tx.body
        (outputBytes tx.body i tx.body.outputs.val.length hash signature.data size) out ∧
      P entry out := by
  obtain ⟨entry, _, origin, test, _, _, _, _, rows⟩ := OutputCountThrough.witness h
  obtain ⟨out, result⟩ := rows.witness
  exact ⟨entry, out, origin, test, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
