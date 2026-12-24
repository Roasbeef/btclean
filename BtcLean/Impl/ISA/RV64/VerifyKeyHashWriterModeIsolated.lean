import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeChosen
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeReach

/-!
  # The complete RV64 ANYONECANPAY input stream

  The effective input count is one. After the selected row's
  sequence, the loop exits without addressing a second row.

  Checked claims:
  * Even at a nonzero signed index the full record is written at position zero.
  * The measured receiver agrees with the independent signing prefix.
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

variable {tx : Tx} {coin : Coin} {input : TxIn} {key token : Script.Token}
    {coins : List Coin} {b : BtcLean.Block}

/-- At the effective count the stream agrees with the entire input
prefix in the independent preimage. -/
theorem completePrefix (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)) (size : hash.length = 20)
    (h : Cursor entry body i (inputCount body method.toUInt32) method
      (records body i (inputCount body method.toUInt32) method
        (Spend.LegacyInputs.keyHashScript hash signature size)) s) :
    let bytes := records body i (inputCount body method.toUInt32) method
      (Spend.LegacyInputs.keyHashScript hash signature size)
    Core.Sha.Buffered s.mem context
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i
        method.toUInt32).take bytes.length) := by
  intro bytes
  unfold bytes
  rw [records, Core.Legacy.records_take valid regular size le_rfl]
  exact h.stream

/-- Every admitted response in a regular ANYONECANPAY transaction
reaches the output decision after the single selected input. -/
theorem reachIsolated_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (one : anyoneCanPay method.toUInt32) :
    let bytes := records tx.body i 0 method (Spend.LegacyInputs.keyHashScript hash token.data size)
    let written := records tx.body i 1 method
      (Spend.LegacyInputs.keyHashScript hash token.data size)
    CountThrough tx i coin input hash token key method (Script.scriptCheck .none coins i tx)
      fun entry out => ∃ start, CheckedTrace permissions out start ∧
        start.pc = coreRV64SignatureHashBase + 312 ∧
        ChosenThrough bytes (Spend.keyHashCode hash token.data) input method start fun t =>
          t.pc = coreRV64SignatureHashBase + 690 ∧ Cursor entry tx.body i 1 method written t ∧
          Core.Sha.Buffered t.mem context
            ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash token.data) tx.body i
              method.toUInt32).take written.length) := by
  intro bytes written
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have count : inputCount tx.body method.toUInt32 = 1 := ite_eq_left one
  apply (reachCount_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry out hashCall _ ready _
  have source := scriptSource hashCall size
  obtain ⟨start, path, pc, cursor, off⟩ := firstCursor ready source.image source.size valid
    (Spend.LegacyInputs.keyHashScript hash token.data size)
  refine ⟨start, path, pc, (cursor.chosen source limits selected ready.positive pc
    (fun _ => off) (by rw [selectedInput, ite_eq_left one])).extend ?_⟩
  rintro t ⟨back, live, _⟩
  rw [count, ite_eq_right (by decide)] at back
  refine ⟨back, live, ?_⟩
  have final := completePrefix (entry := entry) (s := t) (signature := token.data)
    valid regular size
  rw [count] at final
  exact final live

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
