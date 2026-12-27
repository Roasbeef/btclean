import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.GoDigest
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.Wide.Machine

/-!
  # The bytes of hashes and lengths on x86-64

  SHA-1 and SHA-256 store words with the most significant byte first. The
  x86-64 code reverses the bytes of a register and stores it at once.

  Checked claims:
  * Four or eight bytes of a reversed register are the bytes of the word in
    the order of the standard.
  * Cleared words consist of zero bytes.
  * Equal words consist of equal bytes, also if the words overlap.
  * The compiled Go code computes the size of the padding, the free bytes of
    the buffer and the smaller one of two numbers.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {a : Word}

private theorem byte_of (x : BitVec 64) (y : BitVec 32) (h : x.setWidth 8 = y.setWidth 8) :
    UInt8.ofBitVec (x.setWidth 8) = (UInt32.ofBitVec y).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt32.toBitVec_toUInt8]
  exact h

/-- Four bytes of a reversed word. -/
theorem swapped_four {w : BitVec 32} (h : readLE m a 4 = (swap 32 w).setWidth 64) :
    slice m a 4 = Sha256.wordBytes (UInt32.ofBitVec w) := by
  have each : ∀ i : Fin 4, UInt8.ofBitVec (m (a + word i)) =
      UInt8.ofBitVec (((swap 32 w).setWidth 64 >>> (8 * i.val)).setWidth 8) := by
    intro i
    rw [← h]
    exact congrArg _ (readLE_byte m a (by decide) i.isLt).symm
  simp only [slice, each, List.ofFn_succ, List.ofFn_zero, Sha256.wordBytes]
  let byte (i : Nat) := UInt8.ofBitVec (((swap 32 w).setWidth 64 >>> i).setWidth 8)
  change [byte 0, byte 8, byte 16, byte 24] = _
  dsimp only [byte]
  rw [byte_of _ (w >>> 24), byte_of _ (w >>> 16), byte_of _ (w >>> 8), byte_of _ w]
  · rfl
  all_goals
    simp only [swap, swap32, Nat.reduceEqDiff, ↓reduceIte]
    bv_decide

/-- The single bytes of a reversed long word. -/
theorem swapped_byte {x : Word} (h : readLE m a 8 = swap 64 x) {i : Nat} (lt : i < 8) :
    readLE m (a + BitVec.ofNat 64 i) 1 = ((x >>> (56 - 8 * i)).setWidth 8).setWidth 64 := by
  have byte : m (a + word i) = (swap 64 x >>> (8 * i)).truncate 8 := by
    rw [← h, readLE_byte m a (by decide) lt]
  have one (b : Word) : readLE m b 1 = (m b).setWidth 64 := by
    simp [readLE]
  rw [one, ← word, byte]
  clear * - lt
  simp only [swap, swap32, ↓reduceIte]
  interval_cases i <;> simp only [Nat.reduceMul, Nat.reduceSub] <;> bv_decide

/-- Every byte of a cleared array is zero. -/
theorem cleared_byte {k : Nat} (h : ∀ i < k, readLE m (a + BitVec.ofNat 64 (8 * i)) 8 = 0#64)
    {j : Nat} (lt : j < 8 * k) : m (a + BitVec.ofNat 64 j) = 0 := by
  have byte := readLE_byte m (a + BitVec.ofNat 64 (8 * (j / 8))) (w := 8) (i := j % 8) (by decide)
    (Nat.mod_lt _ (by decide))
  rw [h _ (by omega), word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at byte
  rw [← byte]
  simp

/-- Equal parts consist of equal bytes. -/
theorem copied_parts {heap : Memory} {b : Word} {w k : Nat} (pos : 0 < w) (le : w ≤ 8)
    (h : ∀ i < k, readLE heap (a + BitVec.ofNat 64 (w * i)) w =
      readLE m (b + BitVec.ofNat 64 (w * i)) w) :
    ∀ j < w * k, heap (a + word j) = m (b + word j) := by
  intro j lt
  have split (c : Word) : c + word j = c + BitVec.ofNat 64 (w * (j / w)) + word (j % w) := by
    rw [word, word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
  have low : j % w < w := Nat.mod_lt _ pos
  rw [split, split, ← readLE_byte heap _ le low, ← readLE_byte m _ le low,
    h _ ((Nat.div_lt_iff_lt_mul pos).2 (Nat.mul_comm w k ▸ lt))]

/-- Equal words consist of equal bytes. -/
theorem copied_bytes {heap : Memory} {b : Word} {k : Nat}
    (h : ∀ i < k, readLE heap (a + BitVec.ofNat 64 (8 * i)) 8 =
      readLE m (b + BitVec.ofNat 64 (8 * i)) 8) :
    ∀ j < 8 * k, heap (a + word j) = m (b + word j) :=
  copied_parts (by decide) (Nat.le_refl 8) h

/-- The same for the lists of the bytes. -/
theorem copied_words {heap : Memory} {b : Word} {k : Nat}
    (h : ∀ i < k, readLE heap (a + BitVec.ofNat 64 (8 * i)) 8 =
      readLE m (b + BitVec.ofNat 64 (8 * i)) 8) : slice heap a (8 * k) = slice m b (8 * k) :=
  Core.Sha.slice_congr (copied_bytes h)

/-- The code copies 20 bytes with two vectors that overlap. -/
theorem copied_twenty {heap : Memory} {b : Word}
    (first : readLE heap a 4 = ((readLE m b 8 >>> 0).setWidth 32).setWidth 64)
    (mid : readLE heap (a + 4#64) 8 = readLE m (b + 4#64) 8)
    (last : readLE heap (a + 12#64) 8 = readLE m (b + 12#64) 8) :
    slice heap a 20 = slice m b 20 := by
  refine Core.Sha.slice_congr fun j lt => ?_
  have part {o k i : Nat} (same : readLE heap (a + word o) k = readLE m (b + word o) k)
      (le : k ≤ 8) (small : i < k) : heap (a + word (o + i)) = m (b + word (o + i)) := by
    have split (c : Word) : c + word (o + i) = c + word o + word i := by
      rw [word, word, word, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [split, split, ← readLE_byte heap _ le small, ← readLE_byte m _ le small, same]
  rcases Nat.lt_or_ge j 4 with low | low
  · rw [← readLE_byte heap a (w := 4) (by decide) low, first,
      ← readLE_byte m b (w := 8) (by decide) (by omega)]
    clear * - low
    interval_cases j <;> simp only [Nat.reduceMul] <;> bv_decide
  rcases Nat.lt_or_ge j 12 with high | high
  · have := part (o := 4) (i := j - 4) mid (by decide) (by omega)
    rwa [Nat.add_sub_cancel' low] at this
  · have := part (o := 12) (i := j - 12) last (by decide) (by omega)
    rwa [Nat.add_sub_cancel' high] at this

/-- The number of bytes in the buffer. The code computes it with 32 bits. -/
theorem rest_wide {n : Nat} (small : n < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32) =
      BitVec.ofNat 64 (n % 64) := by
  rw [← GoDigest.rest_word n small]
  bv_decide

/-- The same as a natural number. -/
theorem rest_low {n : Nat} (small : n < 2 ^ 63) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32).toNat = n % 64 := by
  have := congrArg BitVec.toNat (rest_wide small)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

/-- The size of the padding in front of the length, as the Go code computes it. -/
theorem pad_count {n : Nat} (small : n < 2 ^ 63) :
    (if (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32).toNat < 56 then
      -(BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32) +
        18446744073709551560#64)
    else -(BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32) +
      18446744073709551496#64)) = BitVec.ofNat 64 (GoDigest.padSize n) := by
  have lt : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [rest_wide small, rest_low small, GoDigest.padSize]
  split <;> bv_omega

/-- The buffer has some free bytes. -/
theorem free_mask {w : Nat} (small : w < 64) :
    (BitVec.ofNat 64 w + 18446744073709551552#64).sshiftRight 63 = BitVec.allOnes 64 := by
  rw [show 18446744073709551552#64 = -BitVec.ofNat 64 64 from rfl, ← BitVec.sub_eq_add_neg,
    RV64.Wide.count_mask (by omega) (by decide), ite_eq_left small]

/-- The number of free bytes in the buffer. -/
theorem free_room {w : Nat} (some : 0 < w) (small : w < 64) :
    -(BitVec.ofNat 64 w + 18446744073709551552#64) = BitVec.ofNat 64 (64 - w) := by
  bv_omega

/-- The smaller one of two numbers. -/
theorem least {a b : Nat} : (if (a : Int) < b then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
    BitVec.ofNat 64 (min a b) := by
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]

end BtcLean.Impl.ISA.X86.Wide
