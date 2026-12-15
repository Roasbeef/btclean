import BtcLean.Impl.ISA.Spend.TxCopyOutputs
import BtcLean.Impl.ISA.Spend.TxRead

/-!
  # Reading the signed output slice

  The caller can use a nonzero sentinel for an empty output
  vector. Only nonempty vectors need a table address.

  Checked claims:
  * The actual edited records agree with the specified output list.
  * Their encoding is the output portion of the signing preimage.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Script.Sighash
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)

open BtcLean.Serialize

/-- SINGLE clears every output before the selected index. -/
def blankCount (i : Nat) (method : UInt32) : Nat :=
  if isSingle method then i else 0

/-- The three output modes use zero, index plus one, or the source length. -/
def outputCount (i n : Nat) (method : UInt32) : Nat :=
  if isNone method then 0 else if isSingle method then i + 1 else n

/-- A nonempty output slice must use the copied table. The length
is checked even when no table slot is read. -/
def OutputSlice (m : Memory) (base : Word) (i n : Nat) (method : UInt32) : Prop :=
  readLE m (base + 8) 8 = word (outputCount i n method) ∧
  (0 < outputCount i n method → readLE m base 8 = outputTable)

variable {m : Memory} {body : TxBody} {i n j : Nat} {method : UInt32} {base : Word}

private theorem outputRead {p a : Word} {x : TxOut}
    (fields : TxRecord.OutputAt m a p x)
    (data : ∀ k (hk : k < x.scriptPubKey.code.val.length),
      m (p + word k) = x.scriptPubKey.code.val[k].toBitVec) :
    TxRead.output m a = x := by
  have script : TxRead.script m (a + 8) = x.scriptPubKey :=
    congrArg Script.mk (Subtype.ext
      (TxRead.readSlice fields.2.1 fields.2.2.1 x.scriptPubKey.code.property data))
  rw [TxRead.output, fields.1, script]

/-- An indexed read returns either the blank output or the exact
source value and script, including an empty locking script. -/
theorem OutputPass.read (pass : OutputPass m body n)
    (valid : j < body.outputs.val.length)
    (data : ∀ k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
      m (TxFixture.outputScript body j + word k) =
        body.outputs.val[j].scriptPubKey.code.val[k].toBitVec) :
    TxRead.output m (outputRow j) = if j < n then blankOutput else body.outputs.val[j] := by
  have h := pass.record j valid
  by_cases lt : j < n
  · simp only [lt, ↓reduceIte] at h ⊢
    apply outputRead h
    intro k hk
    exact False.elim (Nat.not_lt_zero k hk)
  simp only [lt, ↓reduceIte] at h ⊢
  exact outputRead h data

private theorem outputLength (body : TxBody)
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i)) :
    (LegacyOutputs.signing i method body.outputs).val.length =
      outputCount i body.outputs.val.length method := by
  unfold LegacyOutputs.signing outputCount
  split
  · rfl
  split
  next single =>
    have lt : i < body.outputs.val.length := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    simp [LegacyOutputs.selected, Nat.min_eq_left lt]
  rfl

private theorem outputAt (body : TxBody)
    (valid : j < (LegacyOutputs.signing i method body.outputs).val.length) :
    ∃ hj : j < body.outputs.val.length,
      (LegacyOutputs.signing i method body.outputs).val[j] =
        if j < blankCount i method then blankOutput else body.outputs.val[j] := by
  unfold LegacyOutputs.signing blankCount at *
  split at valid
  · exact False.elim (Nat.not_lt_zero j valid)
  next ordinary =>
    simp only [ite_eq_right ordinary]
    split at valid
    next single =>
      simp only [LegacyOutputs.selected, List.length_mapIdx, List.length_take] at valid
      refine ⟨by omega, ?_⟩
      simp only [single, ↓reduceIte, LegacyOutputs.selected, List.getElem_mapIdx,
        List.getElem_take]
    next all =>
      exact ⟨valid, by simp only [ite_eq_right all, Nat.not_lt_zero, ↓reduceIte]⟩

/-- Reading the actual output table and its indicated script bytes
recovers precisely the list committed by the selected hash mode. -/
theorem OutputPass.signing (pass : OutputPass m body (blankCount i method))
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (slice : OutputSlice m base i body.outputs.val.length method)
    (bytes : ∀ j (hj : j < body.outputs.val.length)
      k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
      m (TxFixture.outputScript body j + word k) =
        body.outputs.val[j].scriptPubKey.code.val[k].toBitVec) :
    TxRead.table m base TxRead.output = LegacyOutputs.signing i method body.outputs := by
  apply Subtype.ext
  have count := outputLength body regular
  apply List.ext_getElem
  · simp only [TxRead.table, List.length_ofFn, slice.1, ← count, word,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LegacyOutputs.signing i method body.outputs).property]
  intro j _ valid
  obtain ⟨hj, actual⟩ := outputAt body valid
  have nonempty := (Nat.zero_le j).trans_lt (valid.trans_eq count)
  simp only [TxRead.table, List.getElem_ofFn, slice.2 nonempty, pass.slot j hj,
    pass.read hj (bytes j hj), actual]

/-- The bytes encoded from the reached slice equal the specified
output part of a nonexceptional legacy signing preimage. -/
theorem OutputPass.encode (pass : OutputPass m body (blankCount i method))
    (regular : ¬(isSingle method ∧ body.outputs.val.length ≤ i))
    (slice : OutputSlice m base i body.outputs.val.length method)
    (bytes : ∀ j (hj : j < body.outputs.val.length)
      k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
      m (TxFixture.outputScript body j + word k) =
        body.outputs.val[j].scriptPubKey.code.val[k].toBitVec) :
    Codec.encode (TxRead.table m base TxRead.output) = legacyOutputs body.outputs i method := by
  rw [pass.signing regular slice bytes]
  exact LegacyOutputs.encode_signing regular

end BtcLean.Impl.ISA.Spend.TxCopy
