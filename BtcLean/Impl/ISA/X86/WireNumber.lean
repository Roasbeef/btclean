import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.X86.GoStores
import BtcLean.Serialize.CompactSize

/-!
  # The integers of the wire format in a Go buffer on x86-64

  The serializer stores integers in little-endian order and passes the buffer
  to the digest.

  Checked claims:
  * The bytes of a stored word are those of the wire encoding.
  * A count takes one, three, five or nine bytes.
  * A slice whose bytes are known is the argument of a hash call.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {m : Memory} {buf v : Word} {out : List UInt8} {k n : Nat}

/-- The bytes of a word are its little-endian encoding. -/
theorem number_bytes : ∀ {k : Nat} {v : Word} {w : BitVec (8 * k)}, k ≤ 8 →
    (∀ j < 8 * k, v.getLsbD j = w.getLsbD j) → ∀ i (hi : i < (encodeBitVecLE k w).length),
      (v >>> (8 * i)).truncate 8 = (encodeBitVecLE k w)[i].toBitVec
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, v, w, small, same, 0, _ => by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [encodeBitVecLE, List.getElem_cons_zero, UInt8.toBitVec_ofBitVec,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    rw [Nat.mul_zero, Nat.zero_add, same j (by omega)]
  | k + 1, v, w, small, same, i + 1, hi => by
    have next := number_bytes (v := v >>> 8) (w := (w >>> 8).setWidth (8 * k)) (by omega)
      (fun j hj => by
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true,
          Bool.true_and]
        exact same (8 + j) (by omega)) i (by
          simpa [encodeBitVecLE, List.length_cons] using hi)
    simp only [encodeBitVecLE, List.getElem_cons_succ]
    rw [← next, ← BitVec.shiftRight_add, Nat.mul_succ, Nat.add_comm 8]

/-- A marker is one byte. -/
theorem marker_byte {b : UInt8} (same : v.truncate 8 = b.toBitVec) :
    ∀ i (hi : i < [b].length), (v >>> (8 * i)).truncate 8 = [b][i].toBitVec := fun i hi => by
  obtain rfl : i = 0 := by simpa using hi
  exact same

/-- The bytes of a 32-bit integer. -/
theorem number32 {x : UInt32} (same : v.truncate 32 = x.toBitVec) :
    ∀ i (hi : i < (Codec.encode x).length),
      (v >>> (8 * i)).truncate 8 = (Codec.encode x)[i].toBitVec :=
  number_bytes (k := 4) (w := x.toBitVec) (by decide) fun j hj => by
    rw [← same, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [show j < 32 from hj]

/-- The bytes of a 64-bit integer. -/
theorem number64 {x : UInt64} (same : v = x.toBitVec) :
    ∀ i (hi : i < (Codec.encode x).length),
      (v >>> (8 * i)).truncate 8 = (Codec.encode x)[i].toBitVec :=
  number_bytes (k := 8) (w := x.toBitVec) (by decide) fun _ _ => by rw [same]

/-- A slice with known bytes, as the argument of a call. -/
theorem stored_argument (h : Stored buf out m) (small : out.length < 2 ^ 64) :
    ShaReply.argument m buf (word out.length) = out := by
  have size : (word out.length).toNat = out.length := by
    rw [word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  apply List.ext_getElem
  · rw [ShaReply.argument, List.length_ofFn, size]
  intro i _ hi
  simp only [ShaReply.argument, List.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (h i hi)

/-- The jump above is taken for a larger word. -/
theorem over_words {a b : Nat} (lt : b < a) (small : a < 2 ^ 63) :
    (!(decide ((word a).toNat < (word b).toNat) || word a == word b)) = true := by
  have left : (word a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have right : (word b).toNat = b := Nat.mod_eq_of_lt (by omega)
  have other : word a ≠ word b := fun eq => by
    have value := congrArg BitVec.toNat eq
    rw [left, right] at value
    omega
  rw [left, right]
  simp [other]
  omega

/-- Nothing is stored yet. -/
theorem stored_nil : Stored buf [] m := fun _ hi => absurd hi (Nat.not_lt_zero _)

private theorem measured (small : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  change n % 2 ^ 64 = n
  exact Nat.mod_eq_of_lt small

/-- A count below 253 is one byte. -/
theorem count_short (small : n < 253) : CompactSize.encode (UInt64.ofNat n) =
    CompactSize.encodeFixedWidth 1 (UInt64.ofNat n) := by
  have bound : UInt64.ofNat n < 253 := UInt64.lt_iff_toNat_lt.mpr
    ((measured (n := n) (by omega)).trans_lt small)
  rw [CompactSize.encode, ite_eq_left bound]
  simp only [CompactSize.encodeFixedWidth, encodeBitVecLE, BitVec.setWidth_eq]
  rfl

/-- A count below 2^16 has a marker and two bytes. -/
theorem count_medium (lo : 253 ≤ n) (hi : n < 2 ^ 16) : CompactSize.encode (UInt64.ofNat n) =
    [0xfd] ++ CompactSize.encodeFixedWidth 2 (UInt64.ofNat n) := by
  have same := measured (n := n) (by omega)
  have bound : UInt64.ofNat n < 2 ^ 16 := UInt64.lt_iff_toNat_lt.mpr (same.trans_lt hi)
  have large : ¬UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt_of_le lo
  rw [CompactSize.encode, ite_eq_right large, ite_eq_left bound]
  rfl

/-- A count below 2^32 has a marker and four bytes. -/
theorem count_wide (lo : 2 ^ 16 ≤ n) (hi : n < 2 ^ 32) : CompactSize.encode (UInt64.ofNat n) =
    [0xfe] ++ CompactSize.encodeFixedWidth 4 (UInt64.ofNat n) := by
  have same := measured (n := n) (by omega)
  have bound : UInt64.ofNat n < 2 ^ 32 := UInt64.lt_iff_toNat_lt.mpr (same.trans_lt hi)
  have large : ¬UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt_of_le (le_trans (by decide) lo)
  have bigger : ¬UInt64.ofNat n < 2 ^ 16 := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt_of_le lo
  rw [CompactSize.encode, ite_eq_right large, ite_eq_right bigger, ite_eq_left bound]
  rfl

/-- A larger count has a marker and eight bytes. -/
theorem count_huge (lo : 2 ^ 32 ≤ n) (hi : n < 2 ^ 64) : CompactSize.encode (UInt64.ofNat n) =
    [0xff] ++ CompactSize.encodeFixedWidth 8 (UInt64.ofNat n) := by
  have same := measured hi
  have over {b : UInt64} (le : b.toNat ≤ 2 ^ 32) : ¬UInt64.ofNat n < b := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt_of_le (le.trans lo)
  rw [CompactSize.encode, ite_eq_right (over (by decide)), ite_eq_right (over (by decide)),
    ite_eq_right (over (by decide))]
  rfl

/-- The encoding of a count below 2^32 has at most five bytes. -/
theorem count_length (hi : n < 2 ^ 32) :
    0 < (CompactSize.encode (UInt64.ofNat n)).length ∧
      (CompactSize.encode (UInt64.ofNat n)).length ≤ 5 := by
  rcases Nat.lt_or_ge n 253 with short | lo
  · rw [count_short short, CompactSize.encodeFixedWidth_length]
    exact ⟨by decide, by decide⟩
  rcases Nat.lt_or_ge n (2 ^ 16) with medium | wide
  · rw [count_medium lo medium, List.length_append, CompactSize.encodeFixedWidth_length]
    exact ⟨by decide, by decide⟩
  rw [count_wide wide hi, List.length_append, CompactSize.encodeFixedWidth_length]
  exact ⟨by decide, by decide⟩

/-- The encoding of a count has at most nine bytes. -/
theorem count_most (hi : n < 2 ^ 64) : (CompactSize.encode (UInt64.ofNat n)).length ≤ 9 := by
  rcases Nat.lt_or_ge n (2 ^ 32) with wide | huge
  · exact (count_length wide).2.trans (by decide)
  rw [count_huge huge hi, List.length_append, CompactSize.encodeFixedWidth_length]
  decide

/-- The bytes of a count in one of the fixed widths. -/
theorem number_fixed (small : k ≤ 8) :
    ∀ i (hi : i < (CompactSize.encodeFixedWidth k (UInt64.ofNat n)).length),
      (word n >>> (8 * i)).truncate 8 =
        (CompactSize.encodeFixedWidth k (UInt64.ofNat n))[i].toBitVec :=
  number_bytes small fun j hj => by
    rw [BitVec.getLsbD_setWidth]
    simp only [hj, decide_true, Bool.true_and]
    rfl

end BtcLean.Impl.ISA.X86.Wire
