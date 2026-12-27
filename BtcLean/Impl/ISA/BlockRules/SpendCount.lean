import BtcLean.Block.Weight
import BtcLean.Impl.ISA.BlockRules.CoinRules

/-!
  # The number of coins that a block spends

  Checked claims:
  * `spendCount_le`: a block spends at most as many coins as its stripped size has bytes.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean BtcLean.Serialize

/-- An input takes at least the four bytes of its sequence number. -/
private theorem one_le_input (input : TxIn) : 1 ≤ (Codec.encode input).length := by
  change 1 ≤ (Codec.encode input.prevout ++
    (Codec.encode input.scriptSig ++ Codec.encode input.sequence)).length
  have sequence : (Codec.encode input.sequence).length = 4 :=
    encodeBitVecLE_length 4 input.sequence.toBitVec
  simp only [List.length_append, sequence]
  omega

private theorem inputs_le (inputs : List TxIn) : inputs.length ≤ (encodeElems inputs).length := by
  induction inputs with
  | nil => rfl
  | cons input inputs ih =>
    simp only [List.length_cons, encodeElems, List.length_append]
    have := one_le_input input
    omega

private theorem body_le (tx : Tx) :
    tx.body.inputs.val.length ≤ (Codec.encode tx.body).length := by
  have := inputs_le tx.body.inputs.val
  change _ ≤ (Codec.encode tx.body.version ++
    ((CompactSize.encode (UInt64.ofNat tx.body.inputs.val.length) ++
      encodeElems tx.body.inputs.val) ++ (Codec.encode tx.body.outputs ++
        Codec.encode tx.body.lockTime))).length
  simp only [List.length_append]
  omega

private theorem sum_le (l : List Tx) : (l.map (·.body.inputs.val.length)).sum ≤
    (l.map fun tx => (Codec.encode tx.body).length).sum := by
  induction l with
  | nil => rfl
  | cons tx l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := body_le tx
    omega

/-- A block spends at most as many coins as its stripped size has bytes. -/
theorem spendCount_le (b : Block) : spendCount b ≤ b.strippedSize := by
  rw [Block.strippedSize_eq]
  have some := sum_le b.txs.val
  have tail : spendCount b ≤ (b.txs.val.map (·.body.inputs.val.length)).sum := by
    unfold spendCount
    cases b.txs.val with
    | nil => rfl
    | cons tx l => simp
  omega

end BtcLean.Impl.ISA.BlockRules
