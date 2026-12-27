import BtcLean.Impl.ISA.RV64.Chain.Go.World

/-!
  # The rest of an array of pointers

  A loop writes the first pointer of an array and goes on with the others.

  Checked claims:
  * `owned_rest`: the others can still be written.
  * `rest_apart`: they do not meet the first one.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {e : Word}

/-- The rest of an array of pointers. -/
theorem owned_rest {read write : Word → Prop} {k : Nat}
    (h : Owned read write 8 (e, 8 * (k + 1))) : Owned read write 8 (e + 8#64, 8 * k) := by
  have fit := h.read.1
  have even := h.aligned
  dsimp only at fit even
  have place (i : Nat) : e + 8#64 + BitVec.ofNat 64 i = e + BitVec.ofNat 64 (8 + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨⟨?_, ?_, fun i lt => ?_⟩, ?_, fun i lt => ?_⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [place]
    exact h.read.2 _ (by dsimp only at lt ⊢; omega)
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [place]
    exact h.write.2 _ (by dsimp only at lt ⊢; omega)

/-- It does not meet the first pointer. -/
theorem rest_apart {k : Nat} (small : k < 2 ^ 60) :
    Apart (e + 8#64, 8 * k) (e, 8) := fun x hit other => by
  have split : x - e = x - (e + 8#64) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Hits at hit other
  rw [split, BitVec.toNat_add] at other
  simp only [BitVec.toNat_ofNat] at hit other
  omega

end BtcLean.Impl.ISA.RV64.Go
