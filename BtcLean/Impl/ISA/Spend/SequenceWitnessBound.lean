import BtcLean.Impl.ISA.Spend.SequenceBound
import BtcLean.Script.Spend.SpendContext

/-!
  # The selected btcd witness count fits the Go length field

  Even an empty witness element requires at least one byte for
  its CompactSize count. The transaction encoding therefore
  bounds every input's witness count.

  Checked claims:
  * The selected witness count is bounded by the full transaction size.
  * A block within the weight limit supplies a signed 64-bit count.
-/

namespace BtcLean.Impl.ISA.Spend.SequenceWitnessFields

open Serialize

private theorem payloadCount (xs : List (CountedList UInt8)) :
    xs.length ≤ (encodeElems xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    change (x :: xs).length ≤ (encodeCountedList x ++ encodeElems xs).length
    simp only [List.length_cons, encodeCountedList, List.length_append, CompactSize.encode]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem stackCount {w : WitnessStack} {groups : List WitnessStack}
    (inside : w ∈ groups) : w.val.length ≤ (encodeElems groups).length := by
  induction groups with
  | nil => contradiction
  | cons first rest ih =>
    change _ ≤ (encodeCountedList first ++ encodeElems rest).length
    simp only [encodeCountedList, List.length_append]
    rcases List.mem_cons.mp inside with rfl | h
    · have := payloadCount w.val
      omega
    have := ih h
    omega

/-- Each input's witness count fits within the full transaction encoding. -/
theorem count_le_encode (tx : Tx) (i : Nat) :
    (tx.inputWitness i).length ≤ (Codec.encode tx).length := by
  cases tx with
  | legacy | empty => simp [Tx.inputWitness]
  | segwit version inputs outputs lockTime hw =>
    cases sel : inputs.val[i]? with
    | none => simp [Tx.inputWitness, sel]
    | some input =>
      simp only [Tx.inputWitness, sel, Option.map_some, Option.getD_some, List.length_map]
      have part := stackCount (w := input.witness) (groups := segwitWitnesses inputs)
        (List.mem_map.mpr ⟨input, List.mem_of_getElem? sel, rfl⟩)
      change _ ≤ (encodeTx (.segwit version inputs outputs lockTime hw)).length
      simp only [encodeTx, encodeSegwitBody, List.length_append, List.length_cons]
      omega

/-- Every witness count in a transaction of a weight-bounded block fits
the nonnegative Go int used by the constructor. -/
theorem count_of_weight {b : Block} (h : b.WeightWithinLimit) {tx : Tx}
    (member : tx ∈ b.txs.val) (i : Nat) : (tx.inputWitness i).length < 2 ^ 63 := by
  have count := count_le_encode tx i
  have part : (Codec.encode tx).length ≤ (b.txs.val.map fun t => (Codec.encode t).length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨tx, member, rfl⟩)
  rw [Block.WeightWithinLimit, Block.weight, Block.size_eq, Consensus.maxBlockWeight] at h
  omega

end BtcLean.Impl.ISA.Spend.SequenceWitnessFields
