import BtcLean.Consensus.BlockStateless

/-!
  # The btcd input array covers every transaction within the weight limit

  Even ignoring the prevout and scriptSig, each input contributes
  four sequence bytes to the stripped transaction. The resulting
  count fits the fixture's 16 MiB array of eight-byte pointers.

  Checked claims:
  * The stripped transaction size limit suffices for the array bound.
  * Every member of a block within the weight limit meets the bound.
-/

namespace BtcLean.Impl.ISA.Spend.SequenceFixture

open Serialize

private theorem sequenceBytes (inputs : List TxIn) :
    4 * inputs.length ≤ (encodeElems inputs).length := by
  induction inputs with
  | nil => exact le_rfl
  | cons input rest ih =>
    have sequence : (Codec.encode input.sequence).length = 4 :=
      encodeBitVecLE_length 4 input.sequence.toBitVec
    change 4 * (input :: rest).length ≤
      ((Codec.encode input.prevout ++ (Codec.encode input.scriptSig ++
        Codec.encode input.sequence)) ++ encodeElems rest).length
    simp only [List.length_cons, List.length_append, sequence]
    omega

/-- The stripped size bound leaves room for a pointer to every input
in the constructor fixture's array. -/
theorem count_of_stripped {tx : Tx} (h : tx.StrippedSizeLeMaxStrippedTransactionSize) :
    tx.body.inputs.val.length ≤ 2 ^ 21 := by
  have input := sequenceBytes tx.body.inputs.val
  change (Codec.encode tx.body.version ++ (encodeCountedList tx.body.inputs ++
    (Codec.encode tx.body.outputs ++ Codec.encode tx.body.lockTime))).length ≤
    Consensus.maxStrippedTransactionSize at h
  simp only [encodeCountedList, List.length_append, Consensus.maxStrippedTransactionSize] at h
  omega

/-- Each transaction in a block of at most four million weight units
has at most 2^21 inputs. -/
theorem count_of_weight {b : Block} (h : b.WeightWithinLimit) {tx : Tx}
    (member : tx ∈ b.txs.val) : tx.body.inputs.val.length ≤ 2 ^ 21 := by
  have part : tx.strippedSize ≤ (b.txs.val.map fun t => (Codec.encode t.body).length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨tx, member, rfl⟩)
  apply count_of_stripped
  apply Tx.strippedSize_bound_iff_core.mpr
  refine le_trans (Nat.mul_le_mul_right _ ?_) (Block.strippedSize_bound_of_weight_le h)
  rw [Block.strippedSize_eq]
  exact part.trans (Nat.le_add_left _ _)

end BtcLean.Impl.ISA.Spend.SequenceFixture
