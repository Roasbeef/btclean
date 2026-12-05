import BtcLean.Block.Block
/-!
  # Block size and weight

  Bitcoin Core measures a block two ways (Bitcoin Core v28.0,
  `src/consensus/validation.h:145-156`): the size of its serialization
  without witness data (`GetSerializeSize(TX_NO_WITNESS(block))`) and the
  size of its full serialization (`GetSerializeSize(TX_WITH_WITNESS(block))`).
  The weight is `stripped · (WITNESS_SCALE_FACTOR - 1) + total`, that is
  `3 · stripped + total` (`GetBlockWeight`, `validation.h:153-156`).

  Both serializations come from the existing codecs. The full one is the
  block codec itself. The stripped one is the same header and the same
  CompactSize transaction count, followed by each transaction's `TxBody`
  encoding: `TxBody` is the witness-free serialization (the txid preimage),
  for the legacy, empty and SegWit forms alike, so this is Core's
  `TX_NO_WITNESS` serialization of every transaction.

  The limits these sizes are compared against, and the rules comparing
  them, are in `Consensus/BlockStateless.lean`.

  Checked claims:

  * `Tx.encode_body_length_le`: a transaction's witness-free serialization
    is at most as long as its full serialization.
  * `Block.strippedSize_eq`: the stripped size is 80 header bytes, the
    CompactSize count, and the transactions' stripped sizes.
  * `Block.size_eq`: the total size is 80 header bytes, the CompactSize
    count, and the transactions' full sizes.
  * `Block.strippedSize_le_size`: the stripped size is at most the total size.
  * `Block.length_le_strippedSize`: the stripped size is at least the
    number of transactions.
-/

namespace BtcLean

open BtcLean.Serialize

/-- The witness-free bodies of a block's transactions, as a counted list of
the same length. -/
def Block.strippedTxs (b : Block) : CountedList TxBody :=
  ⟨b.txs.val.map Tx.body, by rw [List.length_map]; exact b.txs.property⟩

/-- The block serialized without witness data: the header, then the
CompactSize-counted transaction bodies. This is Core's
`TX_NO_WITNESS(block)` serialization. -/
def Block.encodeStripped (b : Block) : List UInt8 :=
  Codec.encode b.header ++ Codec.encode b.strippedTxs

/-- The block's size without witness data, in bytes
(`GetSerializeSize(TX_NO_WITNESS(block))`). -/
def Block.strippedSize (b : Block) : Nat :=
  b.encodeStripped.length

/-- The block's size with witness data, in bytes: the length of its full
serialization (`GetSerializeSize(TX_WITH_WITNESS(block))`). -/
def Block.size (b : Block) : Nat :=
  (Codec.encode b).length

/-- The block's weight, `3 · strippedSize + size` (`GetBlockWeight`,
`consensus/validation.h:153-156`, where `WITNESS_SCALE_FACTOR - 1 = 3`). -/
def Block.weight (b : Block) : Nat :=
  b.strippedSize * 3 + b.size

/-- The lengths of `encodeElems` add up over its elements. -/
private theorem encodeElems_length {α : Type} [Codec α] (xs : List α) :
    (encodeElems xs).length = (xs.map fun x => (Codec.encode x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeElems, ih]

/-- A pointwise bound between two functions bounds their sums over a list. -/
private theorem sum_map_le_sum_map {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The four-byte version is a prefix of every body's encoding, so a body
encodes to at least four bytes. -/
private theorem TxBody.four_le_encode_length (body : TxBody) :
    4 ≤ (Codec.encode body).length := by
  change 4 ≤ (Codec.encode body.version
    ++ (Codec.encode body.inputs
      ++ (Codec.encode body.outputs ++ Codec.encode body.lockTime))).length
  have hversion : (Codec.encode body.version).length = 4 :=
    encodeBitVecLE_length 4 body.version.toBitVec
  simp only [List.length_append, hversion]
  omega

/-- A transaction's witness-free serialization (its `TxBody` encoding) is at
most as long as its full serialization. The two are equal for the legacy and
empty forms; the SegWit form adds the marker, the flag and the witnesses. -/
theorem Tx.encode_body_length_le (tx : Tx) :
    (Codec.encode tx.body).length ≤ (Codec.encode tx).length := by
  cases tx with
  | legacy body h => exact le_refl _
  | empty version lockTime =>
    change (Codec.encode version
      ++ (encodeCountedList (⟨[], by simp⟩ : CountedList TxIn)
        ++ (encodeCountedList (⟨[], by simp⟩ : CountedList TxOut)
          ++ Codec.encode lockTime))).length
      ≤ (Codec.encode version ++ 0x00 :: 0x00 :: Codec.encode lockTime).length
    simp only [encodeCountedList, encodeElems, List.length_nil, List.length_append,
      List.length_cons, List.append_nil]
    have hzero : CompactSize.encode (UInt64.ofNat 0) = [0x00] := by decide
    rw [hzero]
    simp only [List.length_cons, List.length_nil]
    omega
  | segwit version ins outs lockTime h =>
    change (Codec.encode version
      ++ (Codec.encode (segwitInputs ins)
        ++ (Codec.encode outs ++ Codec.encode lockTime))).length
      ≤ (Codec.encode version ++ 0x00 :: 0x01 :: encodeSegwitBody ins outs lockTime).length
    simp only [encodeSegwitBody, List.length_append, List.length_cons]
    omega

/-- The stripped size is 80 header bytes, then the CompactSize transaction
count, then the sum of the transactions' witness-free sizes. -/
theorem Block.strippedSize_eq (b : Block) :
    b.strippedSize = 80 + (CompactSize.encode (UInt64.ofNat b.txs.val.length)).length
      + (b.txs.val.map fun tx => (Codec.encode tx.body).length).sum := by
  change (Codec.encode b.header ++ encodeCountedList b.strippedTxs).length = _
  simp only [encodeCountedList, List.length_append, BlockHeader.encode_length,
    encodeElems_length, Block.strippedTxs, List.length_map, List.map_map, Function.comp_def]
  omega

/-- The total size is 80 header bytes, then the CompactSize transaction count,
then the sum of the transactions' full sizes. -/
theorem Block.size_eq (b : Block) :
    b.size = 80 + (CompactSize.encode (UInt64.ofNat b.txs.val.length)).length
      + (b.txs.val.map fun tx => (Codec.encode tx).length).sum := by
  change (Codec.encode b.header ++ encodeCountedList b.txs).length = _
  simp only [encodeCountedList, List.length_append, BlockHeader.encode_length,
    encodeElems_length]
  omega

/-- The stripped size of a block is at most its total size. -/
theorem Block.strippedSize_le_size (b : Block) : b.strippedSize ≤ b.size := by
  rw [Block.strippedSize_eq, Block.size_eq]
  have hsum : (b.txs.val.map fun tx => (Codec.encode tx.body).length).sum
      ≤ (b.txs.val.map fun tx => (Codec.encode tx).length).sum :=
    sum_map_le_sum_map _ fun tx _ => Tx.encode_body_length_le tx
  omega

/-- A block's stripped size is at least its number of transactions: every
transaction body encodes to at least four bytes. -/
theorem Block.length_le_strippedSize (b : Block) : b.txs.val.length ≤ b.strippedSize := by
  rw [Block.strippedSize_eq]
  have hsum : (b.txs.val.map fun _ => 1).sum
      ≤ (b.txs.val.map fun tx => (Codec.encode tx.body).length).sum :=
    sum_map_le_sum_map _ fun tx _ =>
      le_trans (by decide) (TxBody.four_le_encode_length tx.body)
  have hones : (b.txs.val.map fun _ => 1).sum = b.txs.val.length := by
    induction b.txs.val with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  omega

end BtcLean
