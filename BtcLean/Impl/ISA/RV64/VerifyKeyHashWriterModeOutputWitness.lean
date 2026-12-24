import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputPosition

/-!
  # Measured RV64 count and first output decision

  At each linked return, the count in the SHA receiver and the next
  checked site come from the same caller. In particular, NONE uses
  the direct link without interpreting register 18 as an output count.

  Checked claims:
  * The first position follows the actual count return for each response.
  * A concrete path realizes both the computed count and the checked branch.
  * The stream length and bytes are the independent prefix through the count.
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

/-- Either count link reaches the first effective position under
every admitted response, even for the two empty-output paths. -/
theorem reachFirstOutput_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    OutputCountThrough tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) fun entry s =>
        ∃ t, CheckedTrace permissions s t ∧ OutputAt tx.body i 0 method t ∧
          Sending entry tx.body i method
            (outputs tx.body i 0 method
              (Spend.LegacyInputs.keyHashScript hash token.data size)) t := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachOutputCount_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry s hashCall _ pc live _
  exact live.first hashCall.memory.inputs.image size limits regular pc

/-- The count return and first effective position have a joint
execution retaining the exact measured count prefix. -/
theorem existsOutputCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let count := outputCount tx.body i method.toUInt32
    let n := (inputPrefix tx.body method.toUInt32).length +
      41 * inputCount tx.body method.toUInt32 + (Spend.keyHashCode hash token.data).length +
      (CompactSize.encode (UInt64.ofNat count)).length
    ∃ entry s t : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      s.pc = outputLink method ∧ CheckedTrace permissions s t ∧
      OutputAt tx.body i 0 method t ∧ (¬isNone method.toUInt32 → t.regs 18 = word count) ∧
      readLE t.mem (context + 96) 8 = word n ∧ Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash token.data) tx.body i
          method.toUInt32).take n) := by
  intro count n
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨entry, s, origin, test, pc, _, t, run, pos, live⟩ :=
    (reachFirstOutput_of_weight weight member ordered selected spent seq pk size same shape
      last regular).witness
  have len : (outputs tx.body i 0 method
    (Spend.LegacyInputs.keyHashScript hash token.data size)).length = n := by
    have before := Core.Legacy.record_length (method := method.toUInt32) (sig := token.data)
      valid size le_rfl
    dsimp only at before
    rw [ite_eq_left (Core.Legacy.selectedInput_valid valid _)] at before
    rw [outputs_start valid regular, List.length_append, records, before]
  have take := Core.Legacy.output_take (sig := token.data) valid regular size (Nat.zero_le _)
  dsimp only at take
  unfold outputs at len
  rw [len] at take
  have measured := live.stream.count
  rw [outputs, len] at measured
  exact ⟨entry, s, t, origin, test, pc, run, pos, live.count,
    measured, by rw [take]; exact live.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
