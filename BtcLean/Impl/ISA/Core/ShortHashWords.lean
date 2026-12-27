import BtcLean.Impl.ISA.Core.ShaDigest
import BtcLean.Impl.ISA.Core.ShaWords
import BtcLean.Impl.ISA.Core.ShortHashPieces
import BtcLean.Impl.ISA.SerializerAmount

/-!
  # The words of SHA-1 and RIPEMD-160 in memory

  SHA-1 reads and writes words with the most significant byte first,
  RIPEMD-160 with the least significant byte first.

  Checked claims:
  * `rounds_one`: 64 bytes are one call of the compression function.
  * `block_word`: a word of a block is a word in memory, reversed for SHA-1.
  * `slice_counted`: the last word of the padding in memory.
  * `slice_digest`: the digest consists of the bytes of the chaining words.
-/

namespace BtcLean.Impl.ISA.Core.ShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_length slice_add slice_swapped)
open BtcLean.Impl.ISA.Reflect (reverse reverse8)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {h : ShortHash} {m out : Memory} {src ctx dst a : Word}

/-- The value of a word that a little-endian load returned. -/
def order : ShortHash → BitVec 32 → BitVec 32
  | .ripemd160 => id
  | .sha1 => reverse

/-- The four bytes of a word in the digest. -/
def bytes : ShortHash → UInt32 → List UInt8
  | .ripemd160 => Ripemd160.leWordBytes
  | .sha1 => Sha256.wordBytes

/-- The other order is the reverse of the reverse. -/
theorem order_order (h : ShortHash) (x : BitVec 32) : h.order (h.order x) = x := by
  cases h
  · rfl
  · simp only [order, reverse]
    bv_decide

/-- 64 bytes are one block. -/
theorem rounds_one (s : Array UInt32) (m : Memory) (src : Word) :
    h.rounds s (slice m src 64) = h.compress s (block (h.words (slice m src 64)) 0) := by
  rw [rounds, slice_length]
  rfl

/-- A block has sixteen words. -/
theorem block_size (words : Array UInt32) (b : Nat) : (block words b).size = 16 :=
  Sha.block_size words b

private theorem pack_word (h : ShortHash) (x : BitVec 32) :
    (h.pack (UInt8.ofBitVec (x.extractLsb' 0 8)) (UInt8.ofBitVec (x.extractLsb' 8 8))
      (UInt8.ofBitVec (x.extractLsb' 16 8)) (UInt8.ofBitVec (x.extractLsb' 24 8))).toBitVec =
      h.order x := by
  cases h
  · simp only [pack, order, Ripemd160.leWord, id]
    bv_decide
  · simp only [pack, order, Sha256.beWord, reverse]
    bv_decide

/-- A word of a block in memory. -/
theorem block_word (h : ShortHash) (m : Memory) (src : Word) {j : Nat} (lt : j < 16) :
    (block (h.words (slice m src 64)) 0)[j]!.toBitVec =
      h.order ((readLE m (src + word (4 * j)) 4).truncate 32) := by
  have size : (slice m src 64).length = 64 := slice_length _ _ _
  have at_ (k : Nat) : src + word (4 * j + k) = src + word (4 * j) + word k := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  rw [show (block (h.words (slice m src 64)) 0)[j]! = (h.words (slice m src 64))[16 * 0 + j]! from
      Sha.block_word _ _ lt, Nat.mul_zero, Nat.zero_add, words_at _ _ _ (by rw [size]; omega),
    ← pack_word]
  congr 1
  simp only [slice, List.getElem_ofFn, at_, readLE]
  simp only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  generalize m _ = b0
  generalize m _ = b1
  generalize m _ = b2
  generalize m _ = b3
  congr 2 <;> bv_decide

private theorem reversed_bytes (w : BitVec 32) :
    Sha256.wordBytes (UInt32.ofBitVec (reverse w)) = Ripemd160.leWordBytes (UInt32.ofBitVec w) := by
  simp only [Sha256.wordBytes, Ripemd160.leWordBytes, reverse, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- A stored byte as it is loaded again. -/
abbrev stored (x : BitVec 32) : Word := ((x.signExtend 64 >>> 0).setWidth 8).setWidth 64

/-- Four stored bytes of a word in the order of the hash. -/
theorem slice_word {w : BitVec 32} (b0 : readLE out a 1 = stored (h.order w))
    (b1 : readLE out (a + 1#64) 1 = stored (h.order w >>> 8))
    (b2 : readLE out (a + 2#64) 1 = stored (h.order w >>> 16))
    (b3 : readLE out (a + 3#64) 1 = stored (h.order w >>> 24)) :
    slice out a 4 = h.bytes (UInt32.ofBitVec w) := by
  cases h with
  | sha1 => exact slice_swapped b0 b1 b2 b3
  | ripemd160 =>
    have twice : reverse (reverse w) = w := order_order .sha1 w
    rw [bytes, ← reversed_bytes]
    exact slice_swapped (w := reverse w) (by rw [twice]; exact b0) (by rw [twice]; exact b1)
      (by rw [twice]; exact b2) (by rw [twice]; exact b3)

/-- The last eight bytes of the padding as a machine word. -/
def counted : ShortHash → Word → Word
  | .ripemd160 => id
  | .sha1 => reverse8

/-- The last eight bytes of the padding in memory. -/
theorem slice_counted {x : Word} (same : readLE m a 8 = h.counted x) :
    slice m a 8 = h.lengthBytes (UInt64.ofBitVec x) := by
  have plain := SerializerWord.read64 (v := UInt64.ofBitVec (h.counted x)) same
  refine plain.trans ?_
  change BtcLean.Serialize.encodeBitVecLE 8 (h.counted x) = _
  cases h <;>
  · simp only [BtcLean.Serialize.encodeBitVecLE, Sha256.word64Bytes, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true, counted,
      lengthBytes, reverse8, reverse, id]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- The digest consists of the bytes of the chaining words. -/
theorem slice_digest (each : ∀ i < 5, slice out (dst + word (4 * i)) 4 =
    h.bytes (UInt32.ofBitVec ((readLE m (ctx + word (4 * i)) 4).setWidth 32))) :
    slice out dst 20 = h.unpack (chaining m ctx) := by
  have part (i : Nat) (lt : i < 5) : slice out dst (4 * i + 4) =
      slice out dst (4 * i) ++ h.bytes (chaining m ctx)[i]! := by
    rw [slice_add, each i lt, chaining_get m ctx lt]
  rw [show (20 : Nat) = 4 * 4 + 4 from rfl, part 4 (by decide)]
  rw [show (4 * 4 : Nat) = 4 * 3 + 4 from rfl, part 3 (by decide)]
  rw [show (4 * 3 : Nat) = 4 * 2 + 4 from rfl, part 2 (by decide)]
  rw [show (4 * 2 : Nat) = 4 * 1 + 4 from rfl, part 1 (by decide)]
  rw [show (4 * 1 : Nat) = 4 * 0 + 4 from rfl, part 0 (by decide)]
  cases h <;> rfl

end BtcLean.Impl.ISA.Core.ShortHash
