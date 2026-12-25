import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Serialize.CompactSize

/-!
  # CompactSize counts of 2^32 and more

  btcd passes the marker and the eight bytes of such a count to the writer in
  two calls.

  Checked claims:
  * The marker and the 64-bit encoding form the CompactSize encoding.
-/

namespace BtcLean.Impl.ISA.SerializerCompact

open BtcLean.Serialize

variable {n : Nat}

/-- A count of 2^32 or more is a marker and a 64-bit integer. -/
theorem huge (lo : 2 ^ 32 ≤ n) (hi : n < 2 ^ 64) :
    CompactSize.encode (UInt64.ofNat n) = [0xff] ++ Codec.encode (UInt64.ofNat n) := by
  have same : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt hi
  have over {b : UInt64} (le : b.toNat ≤ 2 ^ 32) : ¬UInt64.ofNat n < b := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt_of_le (le.trans lo)
  rw [CompactSize.encode, ite_eq_right (over (by decide)), ite_eq_right (over (by decide)),
    ite_eq_right (over (by decide)), CompactSize.encodeFixedWidth, BitVec.setWidth_eq]
  rfl

end BtcLean.Impl.ISA.SerializerCompact
