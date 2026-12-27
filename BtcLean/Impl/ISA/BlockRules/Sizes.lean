import BtcLean.Block.Weight
import BtcLean.Consensus.TxStateless

/-!
  # Serialized sizes as sums

  Both nodes compute the size of a transaction by adding the sizes of its
  fields. The rule speaks of the length of the serialization. This module
  writes that length as the sum that the compiled loops compute.

  Checked claims:
  * `width_eq`: the four cases of a CompactSize length.
  * `Tx.strippedSize_eq_sum`, `Tx.size_eq_sum`: the size of a transaction
    without and with its witnesses.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Serialize

/-- The number of bytes of the CompactSize form of a number. -/
def width (n : Nat) : Nat :=
  if n < 253 then 1 else if n < 2 ^ 16 then 3 else if n < 2 ^ 32 then 5 else 9

/-- This is the length of the encoding. -/
theorem width_eq {n : Nat} (h : n < 2 ^ 64) :
    (CompactSize.encode (UInt64.ofNat n)).length = width n := by
  have value : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' h
  have one : UInt64.ofNat n < 253 ↔ n < 253 := by rw [UInt64.lt_iff_toNat_lt, value]; rfl
  have two : UInt64.ofNat n < 2 ^ 16 ↔ n < 2 ^ 16 := by rw [UInt64.lt_iff_toNat_lt, value]; rfl
  have four : UInt64.ofNat n < 2 ^ 32 ↔ n < 2 ^ 32 := by rw [UInt64.lt_iff_toNat_lt, value]; rfl
  simp only [CompactSize.encode, one, two, four, width]
  split_ifs <;> simp [CompactSize.encodeFixedWidth_length]

/-- The lengths of the elements add up. -/
theorem elems_length {α : Type} [Codec α] (xs : List α) :
    (encodeElems xs).length = (xs.map fun x => (Codec.encode x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeElems, ih]

/-- The length of a list with its count. -/
theorem list_length {α : Type} [Codec α] (xs : CountedList α) :
    (Codec.encode xs).length =
      width xs.val.length + (xs.val.map fun x => (Codec.encode x).length).sum := by
  change (encodeCountedList xs).length = _
  rw [encodeCountedList, List.length_append, width_eq xs.2, elems_length]

/-- The bytes of a string with its length. -/
def textSize (bytes : List UInt8) : Nat := width bytes.length + bytes.length

/-- This is the length of its encoding. -/
theorem textSize_eq (bytes : CountedList UInt8) : (Codec.encode bytes).length =
    textSize bytes.val := by
  change (encodeCountedList bytes).length = _
  rw [encodeCountedList, List.length_append, width_eq bytes.2,
    BtcLean.Packed.encodeElems_uint8, textSize]

/-- The bytes of an input without its witness. -/
def inputSize (i : TxIn) : Nat := 40 + textSize i.scriptSig.code.val

/-- The bytes of an output. -/
def outputSize (o : TxOut) : Nat := 8 + textSize o.scriptPubKey.code.val

/-- The bytes of a witness. -/
def witnessSize (w : WitnessStack) : Nat :=
  width w.val.length + (w.val.map fun item => textSize item.val).sum

private theorem input_length (i : TxIn) : (Codec.encode i).length = inputSize i := by
  change (Codec.encode i.prevout.txid ++ Codec.encode i.prevout.vout ++
    (Codec.encode i.scriptSig.code ++ Codec.encode i.sequence)).length = _
  have h : (Codec.encode i.prevout.txid).length = 32 := i.prevout.txid.2
  have v : (Codec.encode i.prevout.vout).length = 4 := encodeBitVecLE_length 4 _
  have s : (Codec.encode i.sequence).length = 4 := encodeBitVecLE_length 4 _
  simp only [List.length_append, h, v, s, textSize_eq, inputSize]
  omega

private theorem output_length (o : TxOut) : (Codec.encode o).length = outputSize o := by
  change (Codec.encode o.value ++ Codec.encode o.scriptPubKey.code).length = _
  have v : (Codec.encode o.value).length = 8 := encodeBitVecLE_length 8 _
  simp only [List.length_append, v, textSize_eq, outputSize]

private theorem witness_length (w : WitnessStack) : (Codec.encode w).length = witnessSize w := by
  rw [list_length, witnessSize]
  simp only [textSize_eq]

/-- The inputs of a transaction with their witnesses. A transaction without
witnesses has empty stacks. -/
def slots : Tx → List SegwitInput
  | .legacy body _ => body.inputs.val.map fun i => ⟨i, ⟨[], by simp⟩⟩
  | .empty .. => []
  | .segwit _ inputs .. => inputs.val

/-- Without the witnesses these are the inputs. -/
theorem slots_inputs (tx : Tx) : (slots tx).map (·.input) = tx.body.inputs.val := by
  cases tx <;> simp [slots, Tx.body, Function.comp_def]

/-- There is one for each input. -/
theorem slots_length (tx : Tx) : (slots tx).length = tx.body.inputs.val.length := by
  rw [← slots_inputs, List.length_map]

/-- The transaction carries witness data. -/
def carries (tx : Tx) : Bool := (slots tx).any fun s => !s.witness.val.isEmpty

/-- This is the SegWit form. -/
theorem carries_iff (tx : Tx) : carries tx = tx.isSegWit := by
  cases tx with
  | legacy body h => simp [carries, slots, Tx.isSegWit]
  | empty => rfl
  | segwit v i o l h =>
    simp only [carries, slots, Tx.isSegWit, List.any_eq_true]
    obtain ⟨s, mem, some⟩ := h
    exact ⟨s, mem, by simpa [WitnessStack.NonEmpty] using some⟩

/-- The size without witnesses. -/
theorem strippedSize_eq_sum (tx : Tx) : tx.strippedSize =
    8 + width (slots tx).length + width tx.body.outputs.val.length +
      ((slots tx).map fun s => inputSize s.input).sum +
      (tx.body.outputs.val.map outputSize).sum := by
  change (Codec.encode tx.body.version ++ (Codec.encode tx.body.inputs ++
    (Codec.encode tx.body.outputs ++ Codec.encode tx.body.lockTime))).length = _
  have v : (Codec.encode tx.body.version).length = 4 := encodeBitVecLE_length 4 _
  have l : (Codec.encode tx.body.lockTime).length = 4 := encodeBitVecLE_length 4 _
  have sum : ((slots tx).map fun s => inputSize s.input).sum =
      (tx.body.inputs.val.map fun i => inputSize i).sum := by
    rw [← slots_inputs, List.map_map]
    rfl
  change _ = _ + (tx.body.outputs.val.map fun o => outputSize o).sum
  simp only [List.length_append, v, l, list_length, input_length, output_length, sum, slots_length]
  omega

/-- The size with witnesses. -/
theorem size_eq_sum (tx : Tx) : (Codec.encode tx).length = tx.strippedSize +
    if carries tx then 2 + ((slots tx).map fun s => witnessSize s.witness).sum else 0 := by
  rw [carries_iff]
  cases tx with
  | legacy body h => rfl
  | empty version lockTime => rfl
  | segwit version ins outs lockTime h =>
    change (Codec.encode version ++ 0x00 :: 0x01 ::
      (Codec.encode (segwitInputs ins) ++ Codec.encode outs ++
        encodeElems (segwitWitnesses ins) ++ Codec.encode lockTime)).length =
      (Codec.encode version ++ (Codec.encode (segwitInputs ins) ++
        (Codec.encode outs ++ Codec.encode lockTime))).length + _
    simp only [List.length_append, List.length_cons, elems_length, witness_length, segwitWitnesses,
      List.map_map, Function.comp_def, Tx.isSegWit, ite_true, slots]
    omega

/-- The size of a block without witnesses. -/
theorem block_strippedSize (b : Block) : b.strippedSize =
    80 + width b.txs.val.length + (b.txs.val.map Tx.strippedSize).sum := by
  rw [Block.strippedSize_eq, width_eq b.txs.2]
  rfl

/-- The size of a block. -/
theorem block_size (b : Block) : b.size =
    80 + width b.txs.val.length + (b.txs.val.map fun tx => (Codec.encode tx).length).sum := by
  rw [Block.size_eq, width_eq b.txs.2]

end BtcLean.Impl.ISA.BlockRules
