import BtcLean.Impl.ISA.CompactHuge
import BtcLean.Impl.ISA.Core.ShaDigest
import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Impl.ISA.SerializerCompact

/-!
  # The pieces of a CompactSize encoding in Core

  Core writes a length in one or two pieces: the length itself, or a marker
  and the length with a fixed width.

  Checked claims:
  * The pieces are the CompactSize encoding, for every 64-bit length.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Serialize

variable {m heap : Memory} {a b v : Word}

private theorem tag (x : Word) (at_ : readLE m a 1 = x) :
    slice m a 1 = [UInt8.ofBitVec (x.setWidth 8)] := by
  have zero : a + Tokenizer.word 0 = a := BitVec.add_zero a
  simp only [slice, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, zero]
  rw [byte_read m a, at_]

private theorem below {k : Nat} {n b : UInt64} (lt : n.toBitVec.toNat < k) (eq : k = b.toNat) :
    n < b := UInt64.lt_iff_toNat_lt.mpr (lt.trans_eq eq)

private theorem above {k : Nat} {n b : UInt64} (le : k ≤ n.toBitVec.toNat) (eq : b.toNat ≤ k) :
    ¬n < b := fun lt => Nat.not_lt.mpr (eq.trans le) (UInt64.lt_iff_toNat_lt.mp lt)

/-- A length below 253 is one byte. -/
theorem compact_one (small : v.toNat ≤ 252) (byte : readLE m a 1 = (v.setWidth 8).setWidth 64) :
    slice m a 1 = CompactSize.encode (UInt64.ofBitVec v) := by
  rw [tag _ byte, CompactSize.encode, ite_eq_left (below (Nat.lt_succ_of_le small) rfl)]
  congr 1
  apply UInt8.toBitVec_inj.mp
  rw [UInt64.toBitVec_toUInt8]
  simp

/-- A length below 2^16 has two bytes after the marker. -/
theorem compact_two (low : 253 ≤ v.toNat) (high : v.toNat < 65536) (mark : readLE m a 1 = 253#64)
    (value : readLE heap b 2 = (v.setWidth 16).setWidth 64) :
    slice m a 1 ++ slice heap b 2 = CompactSize.encode (UInt64.ofBitVec v) := by
  have same := SerializerCompact.read16 (m := heap) (src := b)
    (v := UInt16.ofBitVec (v.setWidth 16)) (by rw [value]; simp)
  rw [tag _ mark, CompactSize.encode, ite_eq_right (above low (by decide)),
    ite_eq_left (below high (by decide))]
  exact congrArg _ same

/-- A length below 2^32 has four bytes after the marker. -/
theorem compact_four (low : 65536 ≤ v.toNat) (high : v.toNat < 4294967296)
    (mark : readLE m a 1 = 254#64) (value : readLE heap b 4 = (v.setWidth 32).setWidth 64) :
    slice m a 1 ++ slice heap b 4 = CompactSize.encode (UInt64.ofBitVec v) := by
  have same := SerializerWord.read32 (m := heap) (src := b)
    (v := UInt32.ofBitVec (v.setWidth 32)) (by rw [value]; simp)
  rw [tag _ mark, CompactSize.encode, ite_eq_right (above low (by decide)),
    ite_eq_right (above low (by decide)),
    ite_eq_left (below high (by decide))]
  exact congrArg _ same

/-- Every other length has eight bytes after the marker. -/
theorem compact_eight (low : 4294967296 ≤ v.toNat) (mark : readLE m a 1 = 255#64)
    (value : readLE heap b 8 = v) :
    slice m a 1 ++ slice heap b 8 = CompactSize.encode (UInt64.ofBitVec v) := by
  have same := SerializerWord.read64 (m := heap) (src := b) (v := UInt64.ofBitVec v) value
  rw [tag _ mark, CompactSize.encode, ite_eq_right (above low (by decide)),
    ite_eq_right (above low (by decide)), ite_eq_right (above low (by decide)),
    CompactSize.encodeFixedWidth, BitVec.setWidth_eq]
  exact congrArg _ same

end BtcLean.Impl.ISA.Core.Sha
