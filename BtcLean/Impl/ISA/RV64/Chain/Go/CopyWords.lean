import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # Copies of a structure word by word

  Go copies a structure of a fixed size with one load and one store for each
  word.

  Checked claims:
  * `copy_words`: if all words have the values of their sources then all bytes
    do.
  * `copy_halves`: the same for words of four bytes.
  * `half_copied`: a word of four bytes is the same behind a load and a store.
  * `keyAt_copy`: a copy of a key is the same key.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {m heap : Memory} {a b : Word} {n : Nat}

private theorem byte_eq {w : Nat} (h : readLE heap a w = readLE m b w) (le : w ≤ 8) {i : Nat}
    (lt : i < w) : heap (a + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i) := by
  refine BitVec.eq_of_getLsbD_eq fun j lt' => ?_
  have := congrArg (·.getLsbD (8 * i + j)) h
  simp only [readLE_bit _ _ le, Tokenizer.word] at this
  rw [decide_eq_true (show 8 * i + j < 8 * w by omega), Bool.true_and, Bool.true_and,
    show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega] at this
  exact this

/-- All words of the copy are words of the source. -/
theorem copy_words (h : ∀ k < n, readLE heap (a + BitVec.ofNat 64 (8 * k)) 8 =
    readLE m (b + BitVec.ofNat 64 (8 * k)) 8) : Copy m heap a b (8 * n) := fun i lt => by
  have := byte_eq (h (i / 8) (by omega)) le_rfl (i := i % 8) (by omega)
  rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- All words of four bytes of the copy are words of the source. -/
theorem copy_halves (h : ∀ k < n, readLE heap (a + BitVec.ofNat 64 (4 * k)) 4 =
    readLE m (b + BitVec.ofNat 64 (4 * k)) 4) : Copy m heap a b (4 * n) := fun i lt => by
  have := byte_eq (h (i / 4) (by omega)) (by decide) (i := i % 4) (by omega)
  rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- Four bytes that the program has loaded and stored. -/
theorem half_copied (m : Memory) (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m a 4)) >>> 0)) = readLE m a 4 := by
  simp only [readLE]
  bv_decide

/-- A copy of a key is the same key. -/
theorem keyAt_copy (h : Copy m heap a b n) : keyAt heap a n = keyAt m b n :=
  List.map_congr_left fun i mem => h i (List.mem_range.mp mem)

end BtcLean.Impl.ISA.RV64.Go
