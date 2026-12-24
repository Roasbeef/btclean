import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeInputs

/-!
  # An admitted RV64 signing path through all effective inputs

  Extract one response sequence from universal progress. The
  measured byte count follows from the input vector length and the
  one selected script, including the singleton case.

  Checked claims:
  * A concrete response sequence witnesses the loop exit.
  * The reached row index and stream length count the effective inputs.
  * The receiver contains the exact signing prefix at the output branch.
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

/-- Each universal execution admits a concrete sequence of replies
ending at the original checker and a live output cursor. -/
theorem InputsThrough.witness
    (h : InputsThrough tx i coin input hash token key method size verdict P) :
    let n := inputCount tx.body method.toUInt32
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = verdict ∧ out.pc = coreRV64SignatureHashBase + 690 ∧
      Cursor entry tx.body i n method
        (records tx.body i n method (Spend.LegacyInputs.keyHashScript hash token.data size)) out ∧
      P entry out := by
  obtain ⟨entry, _, _, _, _, origin, test, _, _, _, _, _, _, _, _, rows⟩ :=
    CountThrough.witness h
  obtain ⟨out, exit, live, result⟩ := rows.witness
  exact ⟨entry, out, origin, test, exit, live, result⟩

/-- The final cursor gives both the actual byte count and the
matching prefix of the independent signing preimage. -/
theorem inputs_prefix (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (h : Cursor entry body i (inputCount body method.toUInt32) method
      (records body i (inputCount body method.toUInt32) method
        (Spend.LegacyInputs.keyHashScript hash signature size)) s) :
    let n := (inputPrefix body method.toUInt32).length + 41 * inputCount body method.toUInt32 +
      (Spend.keyHashCode hash signature).length
    readLE s.mem (context + 96) 8 = word n ∧ Core.Sha.Buffered s.mem context
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i
        method.toUInt32).take n) := by
  intro n
  have len := Core.Legacy.record_length (method := method.toUInt32) (sig := signature)
    valid size le_rfl
  dsimp only at len
  rw [ite_eq_left (Core.Legacy.selectedInput_valid valid method.toUInt32)] at len
  have preimage := completePrefix valid regular size h
  have count := h.stream.count
  dsimp only at preimage
  rw [records, len] at count preimage
  exact ⟨count, preimage⟩

/-- A matching spend with a regular method reaches the output
decision with its effective record count and independent prefix. -/
theorem existsInputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let count := inputCount tx.body method.toUInt32
    let n := (inputPrefix tx.body method.toUInt32).length + 41 * count +
      (Spend.keyHashCode hash token.data).length
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64SignatureHashBase + 690 ∧ out.regs 22 = word count ∧
      out.regs 24 = word (104 * count) ∧ out.regs 27 = word i ∧
      readLE out.mem (context + 96) 8 = word n ∧ Core.Sha.Buffered out.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash token.data) tx.body i
          method.toUInt32).take n) := by
  intro count n
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨entry, out, origin, test, pc, live, _⟩ :=
    (reachInputs_of_weight weight member ordered selected spent seq pk size same shape last
      regular).witness
  obtain ⟨_, _, _, _, _, _, _, _, _, walk, offset, chosen⟩ := live.regs
  exact ⟨entry, out, origin, test, pc, walk, offset, chosen, inputs_prefix valid regular live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
