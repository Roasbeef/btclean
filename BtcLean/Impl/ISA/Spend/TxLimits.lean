import BtcLean.Consensus.BlockStateless

/-!
  # Allocation bounds for legacy transaction fields

  The stripped body contains at least 32 outpoint bytes per input,
  eight amount bytes per output, and every byte in both script lists.
  These lower bounds apply independently of the witness data.

  Checked claims:
  * The stripped transaction limit bounds both record counts and both
    script byte totals.
  * The block weight limit suffices for every member transaction.
-/

namespace BtcLean.Impl.ISA.Spend

open Serialize

/-- The two record arrays and the two script areas fit their reserved regions. -/
structure TxLimits (body : TxBody) : Prop where
  /-- There is room for every 96-byte input record. -/
  inputs : body.inputs.val.length ≤ 2 ^ 15
  /-- There is room for every 32-byte output record. -/
  outputs : body.outputs.val.length ≤ 2 ^ 17
  /-- All unlocking scripts together occupy at most one MiB. -/
  unlocking : (body.inputs.val.map (fun txin => txin.scriptSig.code.val.length)).sum ≤ 2 ^ 20
  /-- All locking scripts together occupy at most one MiB. -/
  locking : (body.outputs.val.map (fun txout => txout.scriptPubKey.code.val.length)).sum ≤ 2 ^ 20

namespace TxLimits

private theorem inputSize (xs : List TxIn) :
    32 * xs.length + (xs.map (fun x => x.scriptSig.code.val.length)).sum ≤
      (encodeElems xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    change _ ≤ (((Codec.encode x.prevout.txid ++ Codec.encode x.prevout.vout) ++
      (encodeCountedList x.scriptSig.code ++ Codec.encode x.sequence)) ++ encodeElems xs).length
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_append,
      Bytes.encode_length, encodeCountedList, Packed.encodeElems_uint8]
    omega

private theorem outputSize (xs : List TxOut) :
    8 * xs.length + (xs.map (fun x => x.scriptPubKey.code.val.length)).sum ≤
      (encodeElems xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have amount : (Codec.encode x.value).length = 8 := encodeBitVecLE_length 8 x.value.toBitVec
    change _ ≤ ((Codec.encode x.value ++ encodeCountedList x.scriptPubKey.code) ++
      encodeElems xs).length
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_append, amount,
      encodeCountedList, Packed.encodeElems_uint8]
    omega

/-- A body within the stripped-size limit fits the full legacy transaction layout. -/
theorem of_strippedSize {tx : Tx} (h : tx.StrippedSizeLeMaxStrippedTransactionSize) :
    TxLimits tx.body := by
  have input := inputSize tx.body.inputs.val
  have output := outputSize tx.body.outputs.val
  change (Codec.encode tx.body.version ++ (encodeCountedList tx.body.inputs ++
    (encodeCountedList tx.body.outputs ++ Codec.encode tx.body.lockTime))).length ≤
    Consensus.maxStrippedTransactionSize at h
  simp only [encodeCountedList, List.length_append, Consensus.maxStrippedTransactionSize] at h
  constructor <;> omega

/-- Every transaction in a block within the weight limit fits the full legacy layout. -/
theorem of_weight {b : Block} (h : b.WeightWithinLimit) {tx : Tx} (member : tx ∈ b.txs.val) :
    TxLimits tx.body := by
  have part : tx.strippedSize ≤ (b.txs.val.map fun t => (Codec.encode t.body).length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨tx, member, rfl⟩)
  apply of_strippedSize
  apply Tx.strippedSize_bound_iff_core.mpr
  refine le_trans (Nat.mul_le_mul_right _ ?_) (Block.strippedSize_bound_of_weight_le h)
  rw [Block.strippedSize_eq]
  exact part.trans (Nat.le_add_left _ _)

end TxLimits

end BtcLean.Impl.ISA.Spend
