import BtcLean.Impl.ISA.Core.StackRow
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The serialized size of a witness as Bitcoin Core adds it up

  The budget of a tapscript is the size of the witness plus 50. Core adds the
  size of a length prefix and the length for each item. The limits on the
  number and the length of the items leave prefixes of one and three bytes.

  Checked claims:
  * The sum over the items is the size of the serialized witness.
  * It is below 2^32.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Core
open BtcLean.Script (witnessSerializedSize)

variable {rows : List StackRow} {l : Nat}

/-- The number of bytes of a length or count below 2^16. -/
def prefixSize (l : Nat) : Nat := if l ≤ 252 then 1 else 3

/-- The size of the items with their length prefixes. -/
def rowsSize (rows : List StackRow) : Nat :=
  (rows.map fun row => prefixSize row.bytes.length + row.bytes.length).sum

/-- One more item adds its size and the size of its length prefix. -/
theorem rowsSize_cons (row : StackRow) (rest : List StackRow) : rowsSize (row :: rest) =
    prefixSize row.bytes.length + row.bytes.length + rowsSize rest := rfl

/-- It is the size of the encoding of the number. -/
theorem prefixSize_eq (small : l < 2 ^ 16) :
    (CompactSize.encode (UInt64.ofNat l)).length = prefixSize l := by
  have value : (UInt64.ofNat l).toNat = l := UInt64.toNat_ofNat_of_lt' (by
    change l < 2 ^ 64
    omega)
  unfold CompactSize.encode prefixSize
  simp only [UInt64.lt_iff_toNat_lt, value]
  by_cases short : l ≤ 252
  · rw [ite_eq_left (by change l < 253; omega), ite_eq_left short]
    rfl
  · rw [ite_eq_right (by change ¬l < 253; omega), ite_eq_left (by change l < 65536; omega),
      ite_eq_right short, List.length_cons, CompactSize.encodeFixedWidth_length]

/-- The loop adds up the serialized size of the witness. -/
theorem witnessSize (few : rows.length ≤ 2048) (short : ∀ row ∈ rows, row.bytes.length ≤ 32768) :
    witnessSerializedSize (rows.map StackRow.bytes) = prefixSize rows.length + rowsSize rows := by
  unfold witnessSerializedSize rowsSize
  rw [List.length_map, prefixSize_eq (by omega), List.map_map]
  congr 2
  refine List.map_congr_left fun row mem => ?_
  have := short row mem
  exact congrArg (· + row.bytes.length) (prefixSize_eq (by omega))

/-- The witness is less than four gigabytes. -/
theorem witness_lt (few : rows.length ≤ 2048) (short : ∀ row ∈ rows, row.bytes.length ≤ 32768) :
    witnessSerializedSize (rows.map StackRow.bytes) < 2 ^ 32 := by
  rw [witnessSize few short]
  have each : ∀ x ∈ rows.map (fun row => prefixSize row.bytes.length + row.bytes.length),
      x ≤ 32771 := by
    simp only [List.mem_map]
    rintro x ⟨row, mem, rfl⟩
    have := short row mem
    unfold prefixSize
    split <;> omega
  have sum := List.sum_le_length_nsmul _ _ each
  simp only [List.length_map, smul_eq_mul] at sum
  unfold rowsSize
  rw [prefixSize]
  split <;> omega

end BtcLean.Impl.ISA.Spend
