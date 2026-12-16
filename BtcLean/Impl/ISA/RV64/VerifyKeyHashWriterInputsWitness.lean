import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputsReach

/-!
  # An RV64 signing receiver after every input

  The selected record alone contributes the processed script.
  Its compact length is one byte in either case. Read back the
  cursor, its byte counter and the independent signing prefix at
  the output decision.

  Checked claims:
  * A concrete sequence of returns reaches +690.
  * The row index equals the original input count.
  * The receiver contains the exact signing bytes thus far.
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


/-- One sequence of replies reaches the loop exit with the
original hash call, checker result and complete input cursor. -/
theorem InputsThrough.witness (h : InputsThrough tx i coin input hash signature key size
    verdict P) :
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = verdict ∧ out.pc = coreRV64SignatureHashBase + 690 ∧
      InputCursor entry tx.body i tx.body.inputs.val.length
        (inputBytes tx.body i tx.body.inputs.val.length hash signature.data size) out ∧
      P entry out := by
  obtain ⟨entry, _, origin, test, _, _, write⟩ := SelectedThrough.witness h
  obtain ⟨_, rows⟩ := write.witness
  obtain ⟨out, exit, live, result⟩ := rows.witness
  exact ⟨entry, out, origin, test, exit, live, result⟩

/-- The cursor after all inputs gives the actual byte count and
the matching prefix of the independent preimage for method one. -/
theorem inputs_prefix {body : TxBody} {sig : List UInt8} {entry : State}
    (valid : i < body.inputs.val.length)
    (h : InputCursor entry body i body.inputs.val.length
      (inputBytes body i body.inputs.val.length hash sig size) s) :
    let n := (inputPrefix body 1).length + 41 * body.inputs.val.length +
      (Spend.keyHashCode hash sig).length
    readLE s.mem (context + 96) 8 = word n ∧ Core.Sha.Buffered s.mem context
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig) body i 1).take n) := by
  intro n
  have len := Core.Legacy.records_length (sig := sig) valid size (le_refl _)
  dsimp only at len
  rw [ite_eq_left valid] at len
  have regular : ¬(Script.Sighash.isSingle 1 ∧ body.outputs.val.length ≤ i) :=
    fun h => (by decide : ¬ Script.Sighash.isSingle 1) h.1
  have fit : body.inputs.val.length ≤ inputCount body 1 := le_rfl
  have take := Core.Legacy.records_take (sig := sig) valid regular size fit
  dsimp only at take
  rw [len] at take
  have count := h.stream.count
  rw [inputBytes, len] at count
  exact ⟨count, by unfold n; rw [take]; exact h.stream⟩

/-- A matching ordinary spend reaches the output decision after
writing every input in order, including the selected script once. -/
theorem existsInputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    let count := tx.body.inputs.val.length
    let n := (inputPrefix tx.body 1).length + 41 * count +
      (Spend.keyHashCode hash signature.data).length
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64SignatureHashBase + 690 ∧ out.regs 22 = word count ∧
      out.regs 24 = word (104 * count) ∧ out.regs 27 = word i ∧
      readLE out.mem (context + 96) 8 = word n ∧ Core.Sha.Buffered out.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data) tx.body i
          1).take n) := by
  intro count n
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨entry, out, origin, test, pc, live, _⟩ :=
    (reachInputs_of_weight weight member ordered selected spent seq pk size same shape last).witness
  obtain ⟨_, _, _, _, _, _, _, _, _, walk, offset, chosen⟩ := live.regs
  exact ⟨entry, out, origin, test, pc, walk, offset, chosen, inputs_prefix valid live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
