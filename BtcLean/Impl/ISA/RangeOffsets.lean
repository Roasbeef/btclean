import BtcLean.Impl.ISA.Ranges

/-!
  # Comparing two slots by their offsets

  Two subtractions decide whether slots around the same base overlap. The
  test does not visit the bytes, so it also suits large ranges.

  Checked claims:
  * Slots that pass the test have no common address.
  * The same holds for two lists of slots.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word)
open StackBlock (spots)

/-- Neither slot starts inside the other. -/
def SlotsApart (r s : Word × Nat) : Prop := r.2 ≤ (s.1 - r.1).toNat ∧ s.2 ≤ (r.1 - s.1).toNat

instance (r s : Word × Nat) : Decidable (SlotsApart r s) := by
  unfold SlotsApart
  infer_instance

variable {r s : Word × Nat} {sp : Word} {os zs : List (Word × Nat)}

/-- Ranges that start outside each other have no common address. -/
theorem SlotsApart.apart (h : SlotsApart r s) : Apart r s := by
  obtain ⟨one, two⟩ := h
  intro x hit other
  have hit : (x - r.1).toNat < r.2 := hit
  have other : (x - s.1).toNat < s.2 := other
  rw [BitVec.toNat_sub] at one two hit other
  have := x.isLt
  have := r.1.isLt
  have := s.1.isLt
  omega

/-- Slots around one base compare by their offsets. -/
theorem SlotsApart.spots (h : SlotsApart r s) : Apart (sp + r.1, r.2) (sp + s.1, s.2) := by
  have shift (a b : Word) : sp + a - (sp + b) = a - b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    omega
  refine SlotsApart.apart ⟨?_, ?_⟩ <;> dsimp only <;> rw [shift]
  · exact h.1
  · exact h.2

/-- So do two lists of slots. -/
theorem spots_apart (h : ∀ o ∈ os, ∀ z ∈ zs, SlotsApart o z) :
    ∀ q ∈ spots sp os, ∀ z ∈ spots sp zs, Apart q z := by
  intro q mem z mem'
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  obtain ⟨y, own', rfl⟩ := List.mem_map.mp mem'
  exact (h o own y own').spots

end BtcLean.Impl.ISA
