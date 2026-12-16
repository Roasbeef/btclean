import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Serialize.CompactSize

/-!
  # CompactSize fields at a writer boundary

  Checked claims:
  * A single measured byte encodes every count below 253.
  * An FD or FE marker followed by the measured little-endian
    payload encodes every other count below 2^32.
-/

namespace BtcLean.Impl.ISA.SerializerCompact

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {src : Word} {n : Nat}

/-- Two consecutive bytes whose low word is the given 16-bit
value form its independent wire encoding. -/
theorem read16 {v : UInt16} (same : (readLE m src 2).truncate 16 = v.toBitVec) :
    ShaReply.argument m src 2 = Codec.encode v := by
  change [UInt8.ofBitVec (m (src + word 0)), UInt8.ofBitVec (m (src + word 1))] =
    encodeBitVecLE 2 v.toBitVec
  rw [← same]
  simp only [encodeBitVecLE, List.cons.injEq, and_true, word, readLE]
  constructor
  all_goals
    apply congrArg UInt8.ofBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

private theorem marker (k : Nat) (small : k + 1 < 2 ^ 64) :
    ShaReply.argument m src (word (k + 1)) =
      UInt8.ofBitVec (m src) :: ShaReply.argument m (src + 1) (word k) := by
  apply List.ext_getElem
  · simp only [ShaReply.argument, List.length_ofFn, List.length_cons, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  intro j hj hk
  cases j with
  | zero =>
    simp only [ShaReply.argument, List.getElem_ofFn, List.getElem_cons_zero, word]
    rw [show src + BitVec.ofNat 64 0 = src from BitVec.add_zero _]
  | succ j =>
    simp only [ShaReply.argument, List.getElem_ofFn, List.getElem_cons_succ, word]
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : Word)]
    rfl

private theorem measured (small : n < 2 ^ 32) : (UInt64.ofNat n).toNat = n := by
  change n % 2 ^ 64 = n
  exact Nat.mod_eq_of_lt (by omega)

/-- Below 253 the count itself is the entire one-byte prefix. -/
theorem short (small : n < 253) (byte : m src = (word n).truncate 8) :
    ShaReply.argument m src 1 = CompactSize.encode (UInt64.ofNat n) := by
  have bound : UInt64.ofNat n < 253 := UInt64.lt_iff_toNat_lt.mpr
    ((measured (n := n) (by omega)).trans_lt small)
  rw [CompactSize.encode, ite_eq_left bound]
  change [UInt8.ofBitVec (m (src + 0))] = _
  rw [show src + 0 = src from BitVec.add_zero _, byte]
  rfl

/-- The FD marker and two measured bytes encode a count from
253 through 65535 inclusive. -/
theorem medium (lo : 253 ≤ n) (hi : n < 2 ^ 16) (tag : m src = 0xfd)
    (value : (readLE m (src + 1) 2).truncate 16 = (word n).truncate 16) :
    ShaReply.argument m src 3 = CompactSize.encode (UInt64.ofNat n) := by
  have same := measured (n := n) (by omega)
  have bound : UInt64.ofNat n < 2 ^ 16 := UInt64.lt_iff_toNat_lt.mpr (same.trans_lt hi)
  have large : ¬UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt_of_le lo
  rw [CompactSize.encode, ite_eq_right large, ite_eq_left bound]
  change ShaReply.argument m src (word (2 + 1)) = _
  rw [marker _ (by decide), tag]
  exact congrArg (List.cons 0xfd) (read16 (v := UInt16.ofBitVec ((word n).truncate 16)) value)

/-- The FE marker and four measured bytes encode a count from
65536 up to the unsigned 32-bit bound. -/
theorem wide (lo : 2 ^ 16 ≤ n) (hi : n < 2 ^ 32) (tag : m src = 0xfe)
    (value : (readLE m (src + 1) 4).truncate 32 = (word n).truncate 32) :
    ShaReply.argument m src 5 = CompactSize.encode (UInt64.ofNat n) := by
  have same := measured hi
  have bound : UInt64.ofNat n < 2 ^ 32 := UInt64.lt_iff_toNat_lt.mpr (same.trans_lt hi)
  have large : ¬UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt_of_le (le_trans (by decide) lo)
  have bigger : ¬UInt64.ofNat n < 2 ^ 16 := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt_of_le lo
  rw [CompactSize.encode, ite_eq_right large, ite_eq_right bigger, ite_eq_left bound]
  change ShaReply.argument m src (word (4 + 1)) = _
  rw [marker _ (by decide), tag]
  exact congrArg (List.cons 0xfe)
    (SerializerWord.read32 (v := UInt32.ofBitVec ((word n).truncate 32)) value)

end BtcLean.Impl.ISA.SerializerCompact
