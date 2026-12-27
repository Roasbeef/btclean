import BtcLean.Impl.ISA.Core.StackRow
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The serialized size of a witness as Bitcoin Core adds it up

  The budget of a tapscript is the size of the witness plus 50. Core adds the
  size of a length prefix and the length for each item. A witness in a valid
  block has at most 4,000,000 bytes, so a prefix has one, three or five bytes.

  Checked claims:
  * The sum over the items is the size of the serialized witness.
  * A witness of at most 4,000,000 bytes has at most as many items, and all
    items together are at most as long.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Core
open BtcLean.Script (witnessSerializedSize)

variable {rows : List StackRow} {l : Nat}

/-- The number of bytes of a length or count below 2^32. -/
def prefixSize (l : Nat) : Nat := if l ≤ 252 then 1 else if l ≤ 65535 then 3 else 5

/-- The size of the items with their length prefixes. -/
def rowsSize (rows : List StackRow) : Nat :=
  (rows.map fun row => prefixSize row.bytes.length + row.bytes.length).sum

/-- One more item adds its size and the size of its length prefix. -/
theorem rowsSize_cons (row : StackRow) (rest : List StackRow) : rowsSize (row :: rest) =
    prefixSize row.bytes.length + row.bytes.length + rowsSize rest := rfl

/-- It is the size of the encoding of the number. -/
theorem prefixSize_eq (small : l < 2 ^ 32) :
    (CompactSize.encode (UInt64.ofNat l)).length = prefixSize l := by
  have value : (UInt64.ofNat l).toNat = l := UInt64.toNat_ofNat_of_lt' (by
    change l < 2 ^ 64
    omega)
  unfold CompactSize.encode prefixSize
  simp only [UInt64.lt_iff_toNat_lt, value]
  by_cases short : l ≤ 252
  · rw [ite_eq_left (by change l < 253; omega), ite_eq_left short]
    rfl
  · rw [ite_eq_right (by change ¬l < 253; omega), ite_eq_right short]
    by_cases medium : l ≤ 65535
    · rw [ite_eq_left (by change l < 65536; omega), ite_eq_left medium, List.length_cons,
        CompactSize.encodeFixedWidth_length]
    · rw [ite_eq_right (by change ¬l < 65536; omega), ite_eq_right medium,
        ite_eq_left (by change l < 4294967296; omega), List.length_cons,
        CompactSize.encodeFixedWidth_length]

/-- The loop adds up the serialized size of the witness. -/
theorem witnessSize (few : rows.length ≤ 4000000)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 4000000) :
    witnessSerializedSize (rows.map StackRow.bytes) = prefixSize rows.length + rowsSize rows := by
  unfold witnessSerializedSize rowsSize
  rw [List.length_map, prefixSize_eq (by omega), List.map_map]
  congr 2
  refine List.map_congr_left fun row mem => ?_
  have := short row mem
  exact congrArg (· + row.bytes.length) (prefixSize_eq (by omega))

/-- The size of the witness is far below the range of a signed 64-bit number. -/
theorem witness_lt (few : rows.length ≤ 4000000)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 4000000) :
    witnessSerializedSize (rows.map StackRow.bytes) < 2 ^ 62 := by
  rw [witnessSize few short]
  have prefix_le (l : Nat) : prefixSize l ≤ 5 := by
    unfold prefixSize
    split_ifs <;> omega
  have each : ∀ x ∈ rows.map (fun row => prefixSize row.bytes.length + row.bytes.length),
      x ≤ 4000005 := by
    simp only [List.mem_map]
    rintro x ⟨row, mem, rfl⟩
    have := short row mem
    have := prefix_le row.bytes.length
    omega
  have sum := List.sum_le_length_nsmul _ _ each
  simp only [List.length_map, smul_eq_mul] at sum
  have := prefix_le rows.length
  unfold rowsSize
  omega

/-- The serialized witness has at most as many bytes as a block has units of
weight. -/
def WitnessFits (items : List (List UInt8)) : Prop := witnessSerializedSize items ≤ 4000000

private theorem encode_pos (n : UInt64) : 1 ≤ (CompactSize.encode n).length := by
  unfold CompactSize.encode
  split_ifs <;> simp

namespace WitnessFits

variable {items : List (List UInt8)}

/-- The items have this many bytes together, with one more for each item. -/
theorem total (fits : WitnessFits items) : (items.map fun item => item.length + 1).sum ≤ 4000000 :=
    by
  refine le_trans ?_ fits
  unfold witnessSerializedSize
  refine le_trans (List.sum_le_sum fun item _ => ?_) (Nat.le_add_left _ _)
  have := encode_pos (UInt64.ofNat item.length)
  omega

/-- There are at most this many items. -/
theorem count (fits : WitnessFits items) : items.length ≤ 4000000 := by
  refine le_trans ?_ fits.total
  simp

/-- Each item has at most this many bytes. -/
theorem item (fits : WitnessFits items) {x : List UInt8} (mem : x ∈ items) :
    x.length ≤ 4000000 := by
  have := List.single_le_sum (l := items.map fun item => item.length + 1) (by simp) _
    (List.mem_map_of_mem mem)
  exact (Nat.le_succ _).trans (this.trans fits.total)

/-- The items have at most this many bytes together. -/
theorem flatten (fits : WitnessFits items) : items.flatten.length ≤ 4000000 := by
  refine le_trans ?_ fits.total
  rw [List.length_flatten]
  exact List.sum_le_sum fun item _ => Nat.le_succ _

end WitnessFits

end BtcLean.Impl.ISA.Spend
