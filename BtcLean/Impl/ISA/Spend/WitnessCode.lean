import BtcLean.Impl.ISA.Spend.WitnessSize

/-!
  # The items of a witness as script codes

  A signature hash of Taproot has the annex and the tapscript with their length prefixes. Both are
  items of the witness, and the serialized witness contains them with the same prefixes.

  Checked claims:
  * If the witness fits in a block, then each item with its length prefix has less than 4,000,000
    bytes.
-/

namespace BtcLean.Impl.ISA.Spend.WitnessFits

open BtcLean.Script
open BtcLean.Serialize

variable {items : List (List UInt8)}

/-- An item with its length prefix is shorter than the witness, because the number of items comes
first. -/
theorem code (fits : WitnessFits items) {x : List UInt8} (mem : x ∈ items) :
    (Sighash.serializeScriptCode x).length + 1 ≤ 4000000 := by
  have one := List.single_le_sum (l := items.map fun item =>
    (CompactSize.encode (UInt64.ofNat item.length)).length + item.length) (by simp) _
    (List.mem_map_of_mem mem)
  have first : 1 ≤ (CompactSize.encode (UInt64.ofNat items.length)).length := by
    unfold CompactSize.encode
    split_ifs <;> simp
  have all : witnessSerializedSize items ≤ 4000000 := fits
  unfold witnessSerializedSize at all
  unfold Sighash.serializeScriptCode
  rw [List.length_append]
  omega

end BtcLean.Impl.ISA.Spend.WitnessFits
