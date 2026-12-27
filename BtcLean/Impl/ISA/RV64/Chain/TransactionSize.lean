import BtcLean.Impl.ISA.RV64.Chain.LengthInputs
import BtcLean.Impl.ISA.RV64.Chain.LengthOutputs
import BtcLean.Impl.ISA.RV64.Chain.LengthWitness

/-!
  # The size that Core adds up is the length of the encoding

  Core's stream does not store bytes, it only counts them. This file adds up
  the same sizes and compares the sum with the specified encodings.

  Checked claims:
  * `body_length`: the length of the encoding without witnesses.
  * `encode_length`: the length of the encoding with witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize

/-- The lengths of the encoded elements add up. -/
theorem elems_length {α : Type} [Codec α] {size : α → Nat}
    (each : ∀ x, (Codec.encode x).length = size x) (xs : List α) :
    (encodeElems xs).length = (xs.map size).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [encodeElems, List.length_append, ih, each, List.map_cons, List.sum_cons]

/-- A list is its count and its elements. -/
theorem list_length {α : Type} [Codec α] {size : α → Nat}
    (each : ∀ x, (Codec.encode x).length = size x) (xs : CountedList α) :
    (Codec.encode xs).length = prefixSize xs.val.length + (xs.val.map size).sum := by
  change (CompactSize.encode _ ++ encodeElems _).length = _
  rw [List.length_append, prefixSize_eq xs.property, elems_length each]

/-- A string is its length and its bytes. -/
theorem bytes_length (xs : CountedList UInt8) :
    (Codec.encode xs).length = packedSize xs.val.length := by
  rw [list_length (size := fun _ => 1) fun x => encodeBitVecLE_length 1 x.toBitVec,
    List.map_const', List.sum_replicate_nat, Nat.mul_one, packedSize]

/-- An input is its outpoint, its script and its sequence number. -/
theorem input_length (x : TxIn) : (Codec.encode x).length = inputSize x := by
  change ((Codec.encode x.prevout.txid ++ Codec.encode x.prevout.vout) ++
    (Codec.encode x.scriptSig.code ++ Codec.encode x.sequence)).length = _
  have hash : (Codec.encode x.prevout.txid).length = 32 := x.prevout.txid.length_val
  have index : (Codec.encode x.prevout.vout).length = 4 := encodeBitVecLE_length 4 _
  have sequence : (Codec.encode x.sequence).length = 4 := encodeBitVecLE_length 4 _
  simp only [List.length_append, hash, index, sequence, bytes_length, inputSize]
  omega

/-- An output is its value and its script. -/
theorem output_length (x : TxOut) : (Codec.encode x).length = outputSize x := by
  change (Codec.encode x.value ++ Codec.encode x.scriptPubKey.code).length = _
  have value : (Codec.encode x.value).length = 8 := encodeBitVecLE_length 8 _
  rw [List.length_append, value, bytes_length, outputSize]

/-- A witness stack is its count and its items. -/
theorem stack_length (x : WitnessStack) :
    (Codec.encode x).length = stackSize (x.val.map Subtype.val) := by
  rw [list_length bytes_length, stackSize, itemsSize, List.length_map, List.map_map]
  rfl

/-- The stacks of a transaction with witnesses, in the order of its inputs. -/
theorem witnessStacks_segwit {version : UInt32} {ins : CountedList SegwitInput}
    {outs : CountedList TxOut} {lockTime : UInt32}
    {some : ∃ input, input ∈ ins.val ∧ input.witness.NonEmpty} :
    witnessStacks (.segwit version ins outs lockTime some) =
      (segwitWitnesses ins).map fun x => x.val.map Subtype.val := by
  refine List.ext_getElem (by simp [witnessStacks, Tx.body, segwitWitnesses]) fun i lt _ => ?_
  have lt' : i < ins.val.length := by simpa [witnessStacks, Tx.body] using lt
  simp [witnessStacks, segwitWitnesses, Tx.inputWitness, lt']

/-- The sizes of the parts that every form has. -/
def coreSize (tx : Tx) : Nat :=
  prefixSize tx.body.inputs.val.length + inputsSize tx.body.inputs.val +
    (prefixSize tx.body.outputs.val.length + outputsSize tx.body.outputs.val)

/-- The encoding without witnesses. -/
theorem body_length (tx : Tx) : (Codec.encode tx.body).length = 4 + coreSize tx + 4 := by
  change (Codec.encode tx.body.version ++ (Codec.encode tx.body.inputs ++
    (Codec.encode tx.body.outputs ++ Codec.encode tx.body.lockTime))).length = _
  have version : (Codec.encode tx.body.version).length = 4 := encodeBitVecLE_length 4 _
  have lockTime : (Codec.encode tx.body.lockTime).length = 4 := encodeBitVecLE_length 4 _
  simp only [List.length_append, version, lockTime, list_length input_length,
    list_length output_length, coreSize, inputsSize, outputsSize]
  omega

/-- The encoding with witnesses. -/
theorem encode_length (tx : Tx) : (Codec.encode tx).length =
    if tx.isSegWit then 6 + coreSize tx + stacksSize (witnessStacks tx) + 4
    else 4 + coreSize tx + 4 := by
  cases tx with
  | legacy body some => exact body_length (.legacy body some)
  | empty version lockTime =>
    change (Codec.encode version ++ 0 :: 0 :: Codec.encode lockTime).length = _
    have version : (Codec.encode version).length = 4 := encodeBitVecLE_length 4 _
    have lockTime : (Codec.encode lockTime).length = 4 := encodeBitVecLE_length 4 _
    simp only [List.length_append, List.length_cons, version, lockTime]
    rfl
  | segwit version ins outs lockTime some =>
    change (Codec.encode version ++ 0 :: 1 :: encodeSegwitBody ins outs lockTime).length = _
    have version : (Codec.encode version).length = 4 := encodeBitVecLE_length 4 _
    have lockTime : (Codec.encode lockTime).length = 4 := encodeBitVecLE_length 4 _
    rw [witnessStacks_segwit]
    simp only [encodeSegwitBody, List.length_append, List.length_cons, version, lockTime,
      list_length input_length, list_length output_length, elems_length stack_length, coreSize,
      inputsSize, outputsSize, stacksSize, List.map_map, Tx.isSegWit, Tx.body, segwitInputs,
      Function.comp_def, ite_true]
    omega

end BtcLean.Impl.ISA.RV64.Chain
