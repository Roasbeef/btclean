import BtcLean.Impl.ISA.RV64.Chain.Go.Slots

/-!
  # An array of Go slices

  A slice has three words, so an element of the array has 24 bytes.

  Checked claims:
  * `triple_part`: an element is a part of the array.
  * `triple_owned`: the program may write it.
  * `triples_apart`: two elements do not overlap.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic

variable {n k i : Nat}

/-- An element of an array of slices. -/
theorem triple_part (a : Word) (lt : k < n) :
    Part (a + BitVec.ofNat 64 (24 * k), 24) (a, 24 * n) :=
  Part.at_ (s := (a, 24 * n)) _ _ (by rw [BitVec.toNat_ofNat]; dsimp only; omega)

/-- The program may write an element if it may write the array. -/
theorem triple_owned {read write : Word → Prop} {a : Word} (h : Owned read write 8 (a, 24 * n))
    (lt : k < n) : Owned read write 8 (a + BitVec.ofNat 64 (24 * k), 24) := by
  refine ⟨⟨?_, h.toShown.2.field _ _ (by dsimp only; omega)⟩,
    h.write.field _ _ (by dsimp only; omega)⟩
  have := h.toShown.1
  have := h.toShown.2.1
  dsimp only at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The offset of an address in an element. -/
private theorem triple_hits {p x : Word} (lt : k < n) (small : 24 * n < 2 ^ 64)
    (hit : Hits (p + BitVec.ofNat 64 (24 * k), 24) x) :
    24 * k ≤ (x - p).toNat ∧ (x - p).toNat < 24 * k + 24 := by
  have hit : (x - (p + BitVec.ofNat 64 (24 * k))).toNat < 24 := hit
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat] at hit
  have := (x - p).isLt
  omega

/-- Two elements do not overlap. -/
theorem triples_apart {p : Word} (lt : k < n) (lt' : i < n) (small : 24 * n < 2 ^ 64)
    (ne : k ≠ i) :
    Apart (p + BitVec.ofNat 64 (24 * i), 24) (p + BitVec.ofNat 64 (24 * k), 24) :=
  fun x one two => by
    have := triple_hits lt' small one
    have := triple_hits lt small two
    omega

end BtcLean.Impl.ISA.RV64.Go
