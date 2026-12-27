import BtcLean.Impl.ISA.RV64.Chain.Step.NodeRun

/-!
  # A range as the union of its parts

  Checked claims:
  * `Covered.split`: a range is covered if its two halves are.
  * `Covered.apart`: what is apart from the parts is apart from the range.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic

variable {A B : List (Word × Nat)} {q : Word × Nat} {a b : Word} {n k : Nat}

/-- The two halves cover the range. -/
theorem Covered.split (one : Covered A (a, n)) (two : Covered A (b, k))
    (next : b = a + BitVec.ofNat 64 n) : Covered A (a, n + k) := by
  intro x hit
  have hit : (x - a).toNat < n + k := hit
  rcases Nat.lt_or_ge (x - a).toNat n with low | high
  · exact one x low
  · refine two x ?_
    have shift : x - b = x - a - BitVec.ofNat 64 n := by rw [next]; ring
    rw [Hits, shift, BitVec.toNat_sub, BitVec.toNat_ofNat]
    dsimp only
    omega

/-- What is apart from the parts is apart from the range. -/
theorem Covered.apart (h : Covered A q) {s : Word × Nat} (gap : ∀ t ∈ A, Apart t s) :
    Apart q s := fun x hit other =>
  have ⟨t, mem, hit⟩ := h x hit
  gap t mem x hit other

/-- More ranges cover more. -/
theorem Covered.mono (h : Covered A q) (more : ∀ s ∈ A, s ∈ B) : Covered B q := fun x hit =>
  have ⟨t, mem, hit⟩ := h x hit
  ⟨t, more t mem, hit⟩

end BtcLean.Impl.ISA.RV64.Chain
