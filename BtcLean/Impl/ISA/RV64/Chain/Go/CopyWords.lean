import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # Copies of a structure word by word

  Go copies a structure of a fixed size with one load and one store for each
  word.

  Checked claims:
  * `copy_words`: if all words have the values of their sources then all bytes
    do.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {m heap : Memory} {a b : Word} {n : Nat}

private theorem byte_eq (h : readLE heap a 8 = readLE m b 8) {i : Nat} (lt : i < 8) :
    heap (a + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i) := by
  refine BitVec.eq_of_getLsbD_eq fun j lt' => ?_
  have := congrArg (·.getLsbD (8 * i + j)) h
  simp only [readLE_bit _ _ (Nat.le_refl 8), Tokenizer.word] at this
  rw [decide_eq_true (show 8 * i + j < 8 * 8 by omega), Bool.true_and, Bool.true_and,
    show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega] at this
  exact this

/-- All words of the copy are words of the source. -/
theorem copy_words (h : ∀ k < n, readLE heap (a + BitVec.ofNat 64 (8 * k)) 8 =
    readLE m (b + BitVec.ofNat 64 (8 * k)) 8) : Copy m heap a b (8 * n) := fun i lt => by
  have := byte_eq (h (i / 8) (by omega)) (i := i % 8) (by omega)
  rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

end BtcLean.Impl.ISA.RV64.Go
