import BtcLean.Consensus.IndexWidth
import BtcLean.Impl.ISA.Spend.WitnessSize

/-!
  # The weight limit of a block bounds each witness

  A byte of a witness has one unit of weight, and a block has at most
  4,000,000 units.

  Checked claims:
  * `Tx.witnessSize_le`: the serialized witness of an input is a part of the
    serialized transaction.
  * `WitnessFits.of_weight`: in a block within the weight limit each input of
    each transaction has a witness that fits.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Consensus
open BtcLean.Script (witnessSerializedSize)
open BtcLean.Serialize

variable {tx : Tx} {b : Block} {i : Nat}

private theorem elems_mem {α : Type} [Codec α] {x : α} {xs : List α} (mem : x ∈ xs) :
    (Codec.encode x).length ≤ (encodeElems xs).length := by
  induction xs with
  | nil => simp at mem
  | cons y ys hyp =>
    rw [encodeElems, List.length_append]
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := hyp mem
      omega

private theorem item_size (item : CountedList UInt8) : (Codec.encode item).length =
    (CompactSize.encode (UInt64.ofNat item.val.length)).length + item.val.length := by
  change (encodeCountedList item).length = _
  rw [encodeCountedList, List.length_append, Packed.encodeElems_uint8]

private theorem stack_size (items : List (CountedList UInt8)) : (encodeElems items).length =
    ((items.map fun item => item.val).map fun item =>
      (CompactSize.encode (UInt64.ofNat item.length)).length + item.length).sum := by
  induction items with
  | nil => rfl
  | cons item rest hyp =>
    rw [encodeElems, List.length_append, hyp, item_size]
    rfl

/-- The serialized witness of an input is not longer than the serialized
transaction. A transaction without a witness still has the one byte for the
number of its items. -/
theorem _root_.BtcLean.Tx.witnessSize_le :
    witnessSerializedSize (tx.inputWitness i) ≤ max 1 (Codec.encode tx).length := by
  have none_ : witnessSerializedSize [] ≤ max 1 (Codec.encode tx).length := le_max_left _ _
  cases tx with
  | legacy => exact none_
  | empty => exact none_
  | segwit version inputs outputs lockTime hw =>
    simp only [Tx.inputWitness]
    cases found : inputs.val[i]? with
    | none => simpa [found] using none_
    | some input =>
      refine le_max_of_le_right ?_
      have mem : input ∈ inputs.val := List.mem_of_getElem? found
      have part : (Codec.encode input.witness).length ≤
          (encodeElems (segwitWitnesses inputs)).length :=
        elems_mem (List.mem_map.mpr ⟨input, mem, rfl⟩ : input.witness ∈ segwitWitnesses inputs)
      have size : witnessSerializedSize (input.witness.val.map fun item => item.val) =
          (Codec.encode input.witness).length := by
        change _ = (encodeCountedList input.witness).length
        rw [encodeCountedList, List.length_append, stack_size, witnessSerializedSize,
          List.length_map]
      simp only [Option.map_some, Option.getD_some]
      refine (size.trans_le part).trans ?_
      change _ ≤ (encodeTx (.segwit version inputs outputs lockTime hw)).length
      simp only [encodeTx, encodeSegwitBody, List.length_append, List.length_cons]
      omega

/-- Each witness of a block within the weight limit fits. -/
theorem WitnessFits.of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val) :
    WitnessFits (tx.inputWitness i) := by
  have part : (Codec.encode tx).length ≤
      (b.txs.val.map fun tx => (Codec.encode tx).length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨tx, member, rfl⟩)
  have size := Block.size_eq b
  have total := Tx.witnessSize_le (tx := tx) (i := i)
  unfold Block.WeightWithinLimit Block.weight maxBlockWeight at weight
  unfold WitnessFits
  omega

end BtcLean.Impl.ISA.Spend
