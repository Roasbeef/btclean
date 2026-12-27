import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.Core.ShaFinalize
import BtcLean.Impl.ISA.Reflect.Reverse

/-!
  # The end of a Core SHA-256 hash

  Finalize takes in the padding and the length like any other input. Then it
  stores each chaining word with reversed bytes.

  Checked claims:
  * After the padding the chaining words are those of the hash.
  * The padding is one byte 0x80, some zeros and the length in bits.
  * Four stored bytes of a reversed word are the bytes of the digest.
  * A stored reversed length is the length in the padding.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE readByte)
open BtcLean.Impl.ISA.Reflect (reverse reverse8)
open Tokenizer (word)
open BtcLean.Sha256

variable {m heap out : Memory} {ctx a dst : Word}

/-- The padding ends at a block boundary. -/
theorem padding_length (n : Nat) : (n + (padding n).length) % 64 = 0 := by
  simp only [padding, word64Bytes, List.length_append, List.length_cons, List.length_replicate,
    List.length_nil]
  omega

/-- After the padding the chaining words are final. -/
theorem Taken.finish (h : Taken m heap ctx (padding (readLE m (ctx + 96) 8).toNat)) :
    chaining heap ctx = Sha.finish m ctx := by
  rw [h.state, complete_full]
  · rfl
  · have := padding_length (readLE m (ctx + 96) 8).toNat
    rw [List.length_append, buffered_slice, slice_length, Sha.waiting]
    omega

/-- The padding of a message with `c` bytes: a part of a table and the length. -/
theorem padding_parts (c : Word) :
    padding c.toNat = ((0x80 : UInt8) :: List.replicate 63 0).take ((119 - c).toNat % 64 + 1) ++
      word64Bytes (UInt64.ofBitVec (c <<< 3)) := by
  have count : (64 - (c.toNat + 9) % 64) % 64 = (119 - c).toNat % 64 := by
    have := c.isLt
    rw [BitVec.toNat_sub]
    change _ = (2 ^ 64 - c.toNat + 119) % 2 ^ 64 % 64
    omega
  have bits : UInt64.ofNat (c.toNat * 8) = UInt64.ofBitVec (c <<< 3) := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [padding, count, bits, List.take_succ_cons, List.take_replicate, Nat.min_eq_left (by omega)]

/-- A byte of a memory. -/
theorem byte_read (m : Memory) (x : Word) : m x = (readLE m x 1).setWidth 8 := by
  rw [readByte]
  simp

/-- A chaining word. -/
theorem chaining_get (m : Memory) (ctx : Word) {i : Nat} (lt : i < 8) :
    (chaining m ctx)[i]! = UInt32.ofBitVec ((readLE m (ctx + word (4 * i)) 4).setWidth 32) := by
  rw [getElem!_pos _ _ (by simpa [chaining] using lt)]
  simp [chaining]

/-- A stored byte as it is loaded again. -/
private abbrev stored (x : BitVec 32) : Word := ((x.signExtend 64 >>> 0).setWidth 8).setWidth 64

private theorem byte_of (x y : BitVec 32) (h : x.setWidth 8 = y.setWidth 8) :
    UInt8.ofBitVec ((stored x).setWidth 8) = (UInt32.ofBitVec y).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt32.toBitVec_toUInt8]
  refine Eq.trans ?_ h
  change ((stored x).setWidth 8 : BitVec 8) = _
  unfold stored
  bv_decide

/-- Four bytes of a reversed word. -/
theorem slice_swapped {w : BitVec 32} (b0 : readLE out a 1 = stored (reverse w))
    (b1 : readLE out (a + 1#64) 1 = stored (reverse w >>> 8))
    (b2 : readLE out (a + 2#64) 1 = stored (reverse w >>> 16))
    (b3 : readLE out (a + 3#64) 1 = stored (reverse w >>> 24)) :
    slice out a 4 = wordBytes (UInt32.ofBitVec w) := by
  have zero : a + word 0 = a := BitVec.add_zero a
  simp only [slice, List.ofFn_succ, List.ofFn_zero, wordBytes, Fin.val_zero, Fin.val_succ, zero]
  rw [byte_read out a, b0, byte_read out (a + word (0 + 1)), byte_read out (a + word (0 + 1 + 1)),
    byte_read out (a + word (0 + 1 + 1 + 1))]
  change [_, UInt8.ofBitVec ((readLE out (a + 1#64) 1).setWidth 8),
    UInt8.ofBitVec ((readLE out (a + 2#64) 1).setWidth 8),
    UInt8.ofBitVec ((readLE out (a + 3#64) 1).setWidth 8)] = _
  rw [b1, b2, b3, byte_of _ (w >>> 24), byte_of _ (w >>> 16), byte_of _ (w >>> 8), byte_of _ w]
  · rfl
  all_goals
    unfold reverse
    bv_decide

private theorem store_byte (m : Memory) (a v : Word) {i : Nat} (lt : i < 8) :
    storeLE 8 m a v (a + word i) = (v >>> (8 * i)).setWidth 8 := by
  have dist : (a + word i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [storeLE, dist, ite_eq_left lt]

private theorem byte_of8 (x y : BitVec 64) (h : x.setWidth 8 = y.setWidth 8) :
    UInt8.ofBitVec (x.setWidth 8) = (UInt64.ofBitVec y).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt64.toBitVec_toUInt8]
  exact h

/-- Eight stored bytes of a reversed word. -/
theorem slice_reversed (m : Memory) (a x : Word) :
    slice (storeLE 8 m a (reverse8 x)) a 8 = word64Bytes (UInt64.ofBitVec x) := by
  have each : ∀ i : Fin 8, UInt8.ofBitVec (storeLE 8 m a (reverse8 x) (a + word i)) =
      UInt8.ofBitVec ((reverse8 x >>> (8 * i.val)).setWidth 8) :=
    fun i => congrArg _ (store_byte m a _ i.isLt)
  simp only [slice, each, List.ofFn_succ, List.ofFn_zero, word64Bytes]
  let byte (i : Nat) := UInt8.ofBitVec ((reverse8 x >>> i).setWidth 8)
  change [byte 0, byte 8, byte 16, byte 24, byte 32, byte 40, byte 48, byte 56] = _
  dsimp only [byte]
  rw [byte_of8 _ (x >>> 56), byte_of8 _ (x >>> 48), byte_of8 _ (x >>> 40), byte_of8 _ (x >>> 32),
    byte_of8 _ (x >>> 24), byte_of8 _ (x >>> 16), byte_of8 _ (x >>> 8), byte_of8 _ x]
  · rfl
  all_goals
    unfold reverse8 reverse
    bv_decide

/-- The digest consists of the reversed chaining words. -/
theorem slice_digest (h : ∀ i < 8, slice out (dst + word (4 * i)) 4 =
    wordBytes (UInt32.ofBitVec ((readLE m (ctx + word (4 * i)) 4).setWidth 32))) :
    slice out dst 32 = stateBytes (chaining m ctx) := by
  have part (i : Nat) (lt : i < 8) : slice out dst (4 * i + 4) =
      slice out dst (4 * i) ++ wordBytes (chaining m ctx)[i]! := by
    rw [slice_add, h i lt, chaining_get m ctx lt]
  rw [show (32 : Nat) = 4 * 7 + 4 from rfl, part 7 (by decide)]
  rw [show (4 * 7 : Nat) = 4 * 6 + 4 from rfl, part 6 (by decide)]
  rw [show (4 * 6 : Nat) = 4 * 5 + 4 from rfl, part 5 (by decide)]
  rw [show (4 * 5 : Nat) = 4 * 4 + 4 from rfl, part 4 (by decide)]
  rw [show (4 * 4 : Nat) = 4 * 3 + 4 from rfl, part 3 (by decide)]
  rw [show (4 * 3 : Nat) = 4 * 2 + 4 from rfl, part 2 (by decide)]
  rw [show (4 * 2 : Nat) = 4 * 1 + 4 from rfl, part 1 (by decide)]
  rw [show (4 * 1 : Nat) = 4 * 0 + 4 from rfl, part 0 (by decide)]
  rfl

end BtcLean.Impl.ISA.Core.Sha
