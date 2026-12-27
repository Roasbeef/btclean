import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # Comparing hashes by words on RV64

  The compiler inlines the comparison of two hashes with a constant size as
  four comparisons of double words.

  Checked claims:
  * `words_same`: ranges of 32 bytes agree if their four words do.
  * `hash_words`: two hashes are equal if and only if the four words are.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {a b : Word} {x y : Hash256} {n : Nat}

/-- Two reads agree if and only if the bytes agree. -/
theorem read_same_iff (small : n ≤ 8) :
    readLE m a n = readLE heap b n ↔ ∀ i < n, m (a + word i) = heap (b + word i) := by
  constructor
  · intro same i lt
    rw [← readLE_byte m a small lt, same, readLE_byte heap b small lt]
  · intro same
    clear small
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE, ih fun i lt => same i (by omega)]
      exact congrArg (fun c : BitVec 8 => readLE heap b n ||| (c.zeroExtend 64 <<< (8 * n)))
        (same n (by omega))

private theorem shift (c : Word) (k i : Nat) :
    c + BitVec.ofNat 64 k + word i = c + word (k + i) := by
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]

/-- Ranges of 32 bytes agree if their four words do. -/
theorem words_same (h0 : readLE m a 8 = readLE heap b 8)
    (h1 : readLE m (a + 8#64) 8 = readLE heap (b + 8#64) 8)
    (h2 : readLE m (a + 16#64) 8 = readLE heap (b + 16#64) 8)
    (h3 : readLE m (a + 24#64) 8 = readLE heap (b + 24#64) 8) (i : Nat) (lt : i < 32) :
    m (a + word i) = heap (b + word i) := by
  rw [read_same_iff (le_refl 8)] at h0 h1 h2 h3
  have move (k : Nat) (le : k ≤ i) : k + (i - k) = i := by omega
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i ∧ i < 32) with
    low | ⟨le, less⟩ | ⟨le, less⟩ | ⟨le, less⟩
  · exact h0 i low
  · simpa only [shift, move _ le] using h1 (i - 8) (by omega)
  · simpa only [shift, move _ le] using h2 (i - 16) (by omega)
  · simpa only [shift, move _ le] using h3 (i - 24) (by omega)

/-- Two hashes in memory are equal if and only if the four words are. -/
theorem hash_words (one : Spells a x.bytes m) (two : Spells b y.bytes heap) :
    x = y ↔ readLE m a 8 = readLE heap b 8 ∧ readLE m (a + 8#64) 8 = readLE heap (b + 8#64) 8 ∧
      readLE m (a + 16#64) 8 = readLE heap (b + 16#64) 8 ∧
      readLE m (a + 24#64) 8 = readLE heap (b + 24#64) 8 := by
  have sizeX : x.bytes.length = 32 := x.length_val
  have sizeY : y.bytes.length = 32 := y.length_val
  constructor
  · rintro rfl
    simp only [read_same_iff (le_refl 8)]
    refine ⟨fun i lt => ?_, fun i lt => ?_, fun i lt => ?_, fun i lt => ?_⟩
    · rw [one i (by omega), two i (by omega)]
    all_goals rw [shift, shift, one _ (by omega), two _ (by omega)]
  · rintro ⟨h0, h1, h2, h3⟩
    refine Subtype.ext (List.ext_getElem (sizeX.trans sizeY.symm) fun i lt lt' => ?_)
    have := words_same h0 h1 h2 h3 i (by omega)
    rw [one i lt, two i lt'] at this
    exact UInt8.toBitVec_inj.mp this

end BtcLean.Impl.ISA.RV64.Chain
