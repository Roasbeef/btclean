import BtcLean.Impl.ISA.RV64.Chain.Go.CoinState
import BtcLean.Impl.ISA.RV64.Chain.Go.Note
import BtcLean.Impl.ISA.RV64.Chain.Go.Triples
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The arrays of the blocks to detach

  Checked claims:
  * `DetachRows.same`: unchanged arrays keep their elements.
  * `DetachRows.push`: the loop adds one element to each array.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The first `k` elements of the arrays stand for the first `k` blocks of `xs` and for their
spent coins. These blocks come behind the blocks `F`. -/
def DetachRows (J : VerifyPlace) (xs F : List BtcLean.Block) (c : CoinState) (m : Memory)
    (k : Nat) : Prop :=
  ∀ (j : Nat) (B : BtcLean.Block), j < k → xs[j]? = some B →
    c.blocks (readLE m (J.one + BitVec.ofNat 64 (8 * j)) 8) B ((xs.drop (j + 1) ++ F).length + 1) ∧
      c.spent (readLE m (J.two + BitVec.ofNat 64 (24 * j)) 8,
        readLE m (J.two + BitVec.ofNat 64 (24 * j) + 8#64) 8) B

variable {J : VerifyPlace} {xs F : List BtcLean.Block} {c c' : CoinState} {m m' : Memory}
  {k : Nat} {B : BtcLean.Block} {w a b : Word}

/-- Unchanged arrays keep their elements. -/
theorem DetachRows.same (h : DetachRows J xs F c m k) (le : k ≤ J.vs.length)
    (one : Same (J.one, 8 * J.vs.length) m m') (two : Same (J.two, 24 * J.vs.length) m m')
    (blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n)
    (spent : ∀ x B, c.spent x B → c'.spent x B) : DetachRows J xs F c' m' k := by
  intro j B lt at_
  obtain ⟨block, coins⟩ := h j B lt at_
  have part := triple_part J.two (show j < J.vs.length by omega)
  have p₁ : Part (J.two + BitVec.ofNat 64 (24 * j), 8) (J.two, 24 * J.vs.length) :=
    .trans (by region) part
  have p₂ : Part (J.two + BitVec.ofNat 64 (24 * j) + 8#64, 8) (J.two, 24 * J.vs.length) :=
    .trans (by region) part
  rw [one.read (word_part J.one (show j < J.vs.length by omega)), two.read p₁, two.read p₂]
  exact ⟨blocks _ _ _ block, spent _ _ coins⟩

/-- The loop adds one element to each array. -/
theorem DetachRows.push (h : DetachRows J xs F c m k) (lt : k < J.vs.length)
    (few : 24 * J.vs.length ≤ 2 ^ 32) (at_ : xs[k]? = some B)
    (one : Spares [(J.one, 8 * J.vs.length)] [(J.one + BitVec.ofNat 64 (8 * k), 8)] m m')
    (value : readLE m' (J.one + BitVec.ofNat 64 (8 * k)) 8 = w)
    (two : Spares [(J.two, 24 * J.vs.length)] [(J.two + BitVec.ofNat 64 (24 * k), 24)] m m')
    (data : readLE m' (J.two + BitVec.ofNat 64 (24 * k)) 8 = a)
    (size : readLE m' (J.two + BitVec.ofNat 64 (24 * k) + 8#64) 8 = b)
    (blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n)
    (spent : ∀ x B, c.spent x B → c'.spent x B)
    (block : c'.blocks w B ((xs.drop (k + 1) ++ F).length + 1)) (coins : c'.spent (a, b) B) :
    DetachRows J xs F c' m' (k + 1) := by
  intro j B' low at'
  rcases Nat.lt_succ_iff_lt_or_eq.mp low with less | rfl
  · obtain ⟨block, coins⟩ := h j B' less at'
    have here : j < J.vs.length := by omega
    have part := triple_part J.two here
    have far := triples_apart (p := J.two) lt here (by omega) (by omega)
    rw [one.read_part (word_part J.one here)
      (slots_apart (p := J.one) lt here (by omega) (by omega)) .refl,
      two.read_part part far (by region), two.read_part part far (by region)]
    exact ⟨blocks _ _ _ block, spent _ _ coins⟩
  · obtain rfl : B = B' := Option.some.inj (at_.symm.trans at')
    rw [value, data, size]
    exact ⟨block, coins⟩

end BtcLean.Impl.ISA.RV64.Chain
