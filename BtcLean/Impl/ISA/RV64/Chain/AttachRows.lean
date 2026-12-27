import BtcLean.Impl.ISA.RV64.Chain.Go.CoinState
import BtcLean.Impl.ISA.RV64.Chain.Go.Note
import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The array of the blocks to attach

  Checked claims:
  * `AttachRows.same`: an unchanged array keeps its elements.
  * `AttachRows.push`: the loop adds one element to the array.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The first `k` elements of the array stand for the first `k` blocks of `xs`. These blocks
come behind the blocks `F`, and the lowest one comes first. -/
def AttachRows (J : VerifyPlace) (xs F : List BtcLean.Block) (c : CoinState) (m : Memory)
    (k : Nat) : Prop :=
  ∀ (j : Nat) (B : BtcLean.Block), j < k → xs[j]? = some B →
    c.blocks (readLE m (J.three + BitVec.ofNat 64 (8 * j)) 8) B
      (((xs.take j).reverse ++ F).length + 1)

variable {J : VerifyPlace} {xs F : List BtcLean.Block} {c c' : CoinState} {m m' : Memory}
  {k : Nat} {B : BtcLean.Block} {w : Word}

/-- An unchanged array keeps its elements. -/
theorem AttachRows.same (h : AttachRows J xs F c m k) (le : k ≤ J.ws.length)
    (three : Same (J.three, 8 * J.ws.length) m m')
    (blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n) : AttachRows J xs F c' m' k := by
  intro j B lt at_
  rw [three.read (word_part J.three (show j < J.ws.length by omega))]
  exact blocks _ _ _ (h j B lt at_)

/-- The loop adds one element to the array. -/
theorem AttachRows.push (h : AttachRows J xs F c m k) (lt : k < J.ws.length)
    (few : 8 * J.ws.length ≤ 2 ^ 32) (at_ : xs[k]? = some B)
    (three : Spares [(J.three, 8 * J.ws.length)] [(J.three + BitVec.ofNat 64 (8 * k), 8)] m m')
    (value : readLE m' (J.three + BitVec.ofNat 64 (8 * k)) 8 = w)
    (blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n)
    (block : c'.blocks w B (((xs.take k).reverse ++ F).length + 1)) :
    AttachRows J xs F c' m' (k + 1) := by
  intro j B' low at'
  rcases Nat.lt_succ_iff_lt_or_eq.mp low with less | rfl
  · have here : j < J.ws.length := by omega
    rw [three.read_part (word_part J.three here)
      (slots_apart (p := J.three) lt here (by omega) (by omega)) .refl]
    exact blocks _ _ _ (h j B' less at')
  · obtain rfl : B = B' := Option.some.inj (at_.symm.trans at')
    rw [value]
    exact block

end BtcLean.Impl.ISA.RV64.Chain
