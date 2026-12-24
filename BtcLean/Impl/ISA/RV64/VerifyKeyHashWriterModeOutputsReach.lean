import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputRows
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputWitness

/-!
  # All effective RV64 outputs from the selected caller

  A single continuation covers the full output vector, NONE and
  every in-range SINGLE position under either input mode. The
  lock-time load follows the final comparison or the NONE count.

  Checked claims:
  * Each service response reaches the lock time with the completed vector.
  * The same selected caller has an actual sequence of responses.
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

/-- The effective count and every corresponding row lead to the
checked lock-time site on the same signing path. -/
def OutputsThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (token key : Script.Token) (method : UInt8) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let n := outputCount tx.body i method.toUInt32
  OutputCountThrough tx i coin input hash token key method size verdict fun entry s =>
    ∃ first, CheckedTrace permissions s first ∧
      OutputRows tx.body i method
        (Spend.LegacyInputs.keyHashScript hash token.data size) 0 n first fun out =>
        out.pc = coreRV64SignatureHashBase + 710 ∧
        Sending entry tx.body i method
          (outputs tx.body i n method
            (Spend.LegacyInputs.keyHashScript hash token.data size)) out ∧
        next entry out

/-- Each return path reaches the actual lock-time load after
all effective outputs of the original method. -/
theorem reachOutputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    OutputsThrough tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachFirstOutput_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  rintro ptr address array r q v entry s hashCall _ _ _ ⟨first, path, pos, start⟩
  have init : AtOutput entry tx.body i 0 method
    (outputs tx.body i 0 method (Spend.LegacyInputs.keyHashScript hash token.data size))
      first := ⟨.inl pos, start⟩
  refine ⟨first, path, (init.walk hashCall.memory.inputs.image size hashCall.memory.inputs.guard
    limits (scriptSource hashCall size).held.1.bound selected regular
    (by rw [Nat.zero_add])).extend ?_⟩
  intro out finished
  rw [Nat.zero_add] at finished
  exact ⟨finished.1.exit, finished.2, trivial⟩

/-- Every later continuation receives the original checker call,
the live stream and the actual lock-time site. -/
theorem OutputsThrough.extend
    (h : OutputsThrough tx i coin input hash token key method size verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash token.data key.data
        ptr address array r q method v entry →
      SelectedHash tx i coin hash token.data method entry →
      out.pc = coreRV64SignatureHashBase + 710 →
      Sending entry tx.body i method
        (outputs tx.body i (outputCount tx.body i method.toUInt32) method
          (Spend.LegacyInputs.keyHashScript hash token.data size))
        out → P entry out → Q entry out) :
    OutputsThrough tx i coin input hash token key method size verdict Q := by
  apply OutputCountThrough.extend h
  rintro ptr address array r q v entry s hashCall origin _ _ ⟨first, path, run⟩
  refine ⟨first, path, run.extend ?_⟩
  rintro out ⟨pc, live, result⟩
  exact ⟨pc, live, step hashCall origin pc live result⟩

/-- A permitted execution reaches lock time with the original
checker and the actual receiver for the complete effective vector. -/
theorem OutputsThrough.witness
    (h : OutputsThrough tx i coin input hash token key method size verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = verdict ∧ out.pc = coreRV64SignatureHashBase + 710 ∧
      Sending entry tx.body i method
        (outputs tx.body i (outputCount tx.body i method.toUInt32) method
          (Spend.LegacyInputs.keyHashScript hash token.data size))
        out ∧ P entry out := by
  obtain ⟨entry, _, origin, test, _, _, _, _, rows⟩ := OutputCountThrough.witness h
  obtain ⟨out, result⟩ := rows.witness
  exact ⟨entry, out, origin, test, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
