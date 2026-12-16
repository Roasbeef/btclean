import BtcLean.Impl.ISA.Spend.TxCopyOutputSigning
import BtcLean.Impl.ISA.Spend.LegacySigning

/-!
  # Reading one output from the legacy signing slice

  The output table retains its original order even when SINGLE
  shortens the vector and replaces earlier rows with blank outputs.

  Checked claims:
  * The measured count never exceeds the original output length.
  * Each active slot identifies the actual row and script pointer.
  * Its amount, script length and payload give the effective output.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash

variable {m : Memory} {body : TxBody} {i j : Nat} {base : Word}
  {code : Script} {method : UInt32} {x : TxOut}

/-- An active output occupies the same row as before the signing edits. -/
structure OutputIndexed (m : Memory) (base : Word) (body : TxBody)
    (i j : Nat) (method : UInt32) (x : TxOut) : Prop where
  /-- The original record lies within the copied table. -/
  valid : j < body.outputs.val.length
  /-- The nonempty header points to the copied table. -/
  address : readLE m base 8 = outputTable
  /-- The actual slot points at the corresponding row. -/
  slot : readLE m (readLE m base 8 + word (8 * j)) 8 = outputRow j
  /-- A blank row has a nil pointer and every other row retains its script address. -/
  pointer : readLE m (outputRow j + 8) 8 =
    if j < blankCount i method then 0 else TxFixture.outputScript body j
  /-- The measured script has no spare capacity. -/
  capacity : readLE m (outputRow j + 24) 8 = readLE m (outputRow j + 16) 8
  /-- Reading the record recovers the effective output. -/
  record : TxRead.output m (outputRow j) = x

/-- The effective count equals the header count and fits the original table. -/
theorem OutputPass.measured (pass : OutputPass m body (blankCount i method))
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (slice : OutputSlice m base i body.outputs.val.length method)
    (bytes : ∀ j (hj : j < body.outputs.val.length)
      k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
      m (TxFixture.outputScript body j + word k) =
        body.outputs.val[j].scriptPubKey.code.val[k].toBitVec) :
    (LegacyOutputs.signing i method body.outputs).val.length =
        outputCount i body.outputs.val.length method ∧
    (LegacyOutputs.signing i method body.outputs).val.length ≤ body.outputs.val.length := by
  have bound : outputCount i body.outputs.val.length method ≤ body.outputs.val.length := by
    unfold outputCount
    split
    · exact Nat.zero_le _
    split
    · rename_i single
      exact Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    exact le_rfl
  have small : outputCount i body.outputs.val.length method < 2 ^ 64 :=
    lt_of_le_of_lt (bound.trans pass.count) (by decide)
  rw [← pass.signing regular slice bytes]
  simp only [TxRead.table, List.length_ofFn, slice.1, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]
  exact ⟨trivial, bound⟩

/-- An active effective output still uses its original slot and script
address, except that a blanked row uses a nil pointer. -/
theorem OutputPass.indexed (pass : OutputPass m body (blankCount i method))
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (slice : OutputSlice m base i body.outputs.val.length method)
    (bytes : ∀ j (hj : j < body.outputs.val.length)
      k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
      m (TxFixture.outputScript body j + word k) =
        body.outputs.val[j].scriptPubKey.code.val[k].toBitVec)
    (active : j < (LegacySigning.modified body i code method).outputs.val.length) :
    OutputIndexed m base body i j method
      (LegacySigning.modified body i code method).outputs.val[j] := by
  have count := pass.measured regular slice bytes
  have valid := Nat.lt_of_lt_of_le active count.2
  have address := slice.2 ((Nat.zero_le j).trans_lt (active.trans_eq count.1))
  have slot := pass.slot j valid
  rw [← address] at slot
  have header := (pass.record j valid).2
  refine ⟨valid, address, slot, header.1, ?_, ?_⟩
  · have cap := header.2.2.trans header.2.1.symm
    rw [BitVec.add_assoc, BitVec.add_assoc] at cap
    exact cap
  have same : (LegacySigning.modified body i code method).outputs =
      TxRead.table m base TxRead.output := (pass.signing regular slice bytes).symm
  rw [← slot]
  generalize (LegacySigning.modified body i code method).outputs = outputs at same active ⊢
  subst outputs
  simp only [TxRead.table, List.getElem_ofFn]

/-- The amount and script of an effective output come from the measured
word, length and byte slice at the active row. -/
theorem OutputIndexed.fields (entry : OutputIndexed m base body i j method x) :
    let src := outputRow j
    readLE m src 8 = x.value.toBitVec ∧
    readLE m (src + 16) 8 = word x.scriptPubKey.code.val.length ∧
    ShaReply.argument m (readLE m (src + 8) 8) (readLE m (src + 16) 8) =
      x.scriptPubKey.code.val := by
  rw [← entry.record]
  intro src
  have off : src + 8 + 8 = src + 16 := by rw [BitVec.add_assoc]; rfl
  refine ⟨rfl, ?_, ?_⟩
  · change _ = word (TxRead.slice m (src + 8)).length
    rw [TxRead.slice, off, ShaReply.argument, List.length_ofFn]
    simp [word]
  change _ = TxRead.slice m (src + 8)
  rw [TxRead.slice, off]

end BtcLean.Impl.ISA.Spend.TxCopy
