import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.GoDigest
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.Wide.Machine

/-!
  # The bytes of hashes and lengths on x86-64

  SHA-1 and SHA-256 store words with the most significant byte first. The
  x86-64 code reverses the bytes of a register and stores it at once.

  Checked claims:
  * Four or eight bytes of a reversed register are the bytes of the word in
    the order of the standard.
  * Cleared words consist of zero bytes.
  * Equal words consist of equal bytes.
  * The compiled Go code computes the size of the padding.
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

/-- Equal words consist of equal bytes. -/
theorem copied_bytes {heap : Memory} {b : Word} {k : Nat}
    (h : ∀ i < k, readLE heap (a + BitVec.ofNat 64 (8 * i)) 8 =
      readLE m (b + BitVec.ofNat 64 (8 * i)) 8) :
    ∀ j < 8 * k, heap (a + word j) = m (b + word j) := by
  intro j lt
  have split (c : Word) : c + word j = c + BitVec.ofNat 64 (8 * (j / 8)) + word (j % 8) := by
    rw [word, word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
  have low : j % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [split, split, ← readLE_byte heap _ (w := 8) (by decide) low,
    ← readLE_byte m _ (w := 8) (by decide) low, h _ (by omega)]

/-- The same for the lists of the bytes. -/
theorem copied_words {heap : Memory} {b : Word} {k : Nat}
    (h : ∀ i < k, readLE heap (a + BitVec.ofNat 64 (8 * i)) 8 =
      readLE m (b + BitVec.ofNat 64 (8 * i)) 8) : slice heap a (8 * k) = slice m b (8 * k) :=
  Core.Sha.slice_congr (copied_bytes h)

/-- The size of the padding in front of the length, as the Go code computes it. -/
theorem pad_count {n : Nat} (small : n < 2 ^ 63) :
    (if (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32).toNat < 56 then
      -(BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32) +
        18446744073709551560#64)
    else -(BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32) +
      18446744073709551496#64)) = BitVec.ofNat 64 (GoDigest.padSize n) := by
  have rest : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32) =
      BitVec.ofNat 64 (n % 64) := by
    rw [← GoDigest.rest_word n small]
    bv_decide
  have low : (BitVec.setWidth 32 (BitVec.ofNat 64 n) &&& 63#32).toNat = n % 64 := by
    have := congrArg BitVec.toNat rest
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  have lt : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [rest, low, GoDigest.padSize]
  split <;> bv_omega

end BtcLean.Impl.ISA.X86.Wide
