import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # Slices of ranges and copies in pieces

  A loop over a row of records works on one slice of the row in each round.

  Checked claims:
  * Permissions of a range hold for its slices.
  * Copies of consecutive slices make up a copy of the whole.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {a b dst src : Word} {n al : Nat} {m start heap out : Memory} {rs : List (Word × Nat)}

/-- A slice of a range is a part of it. -/
theorem part_slice {o k : Nat} (fit : o + k ≤ n) : Part (a + BitVec.ofNat 64 o, k) (a, n) := by
  refine Part.at_ (s := (a, n)) _ k ?_
  rw [BitVec.toNat_ofNat]
  exact (Nat.add_le_add_right (Nat.mod_le _ _) _).trans fit

/-- A slice of a readable range is readable. -/
theorem shown_slice {read : Word → Prop} (h : Shown read al (a, n)) {o k : Nat}
    (fit : o + k ≤ n) : Shown read 1 (a + BitVec.ofNat 64 o, k) :=
  ⟨Nat.mod_one _, h.read.field o k fit⟩

/-- The program may use a slice of its range. -/
theorem owned_slice {read write : Word → Prop} (h : Owned read write al (a, n)) {o k : Nat}
    (fit : o + k ≤ n) : Owned read write 1 (a + BitVec.ofNat 64 o, k) :=
  ⟨shown_slice h.toShown fit, h.write.field o k fit⟩

/-- An address outside a range is outside its parts. -/
theorem outside_part {x : Word} {r s : Word × Nat} (gap : Outside rs x) (mem : r ∈ rs)
    (part : Part s r) : s.2 ≤ (x - s.1).toNat :=
  Nat.not_lt.mp fun hit => absurd (part x hit) (Nat.not_lt.mpr (gap r mem))

/-- Changes to parts of ranges are changes to the ranges. -/
theorem changes_parts {qs : List (Word × Nat)} (h : Changes rs m heap)
    (parts : ∀ r ∈ rs, ∃ q ∈ qs, Part r q) : Changes qs m heap := fun x gap =>
  h x fun r mem => by
    obtain ⟨q, mem', part⟩ := parts r mem
    exact outside_part gap mem' part

/-- Two copies in a row are one copy. -/
theorem copy_append {k : Nat} (one : Copy m heap dst src n)
    (two : Copy m heap (dst + BitVec.ofNat 64 n) (src + BitVec.ofNat 64 n) k) :
    Copy m heap dst src (n + k) := fun i lt => by
  by_cases low : i < n
  · exact one i low
  · have := two (i - n) (by omega)
    rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]
      at this

/-- A copy survives changes elsewhere. -/
theorem copy_keep (h : Copy m heap dst src n) (c : Changes rs heap out)
    (gap : ∀ r ∈ rs, Apart r (dst, n)) : Copy m out dst src n := fun i lt =>
  (c.byte (fun r mem => (gap r mem).reads) lt).trans (h i lt)

/-- A range that does not change is its own copy. -/
theorem changes_copy (c : Changes rs m heap) (gap : ∀ r ∈ rs, Apart r (a, n)) :
    Copy m heap a a n := copy_keep (fun _ _ => rfl) c gap

/-- A copy of a copy. -/
theorem copy_trans (h : Copy heap out dst b n) (k : Copy m heap b src n) :
    Copy m out dst src n := fun i lt => (h i lt).trans (k i lt)

/-- The start of a copy. -/
theorem copy_head {k : Nat} (h : Copy m heap dst src n) (le : k ≤ n) : Copy m heap dst src k :=
  fun i lt => h i (lt_of_lt_of_le lt le)

/-- A slice of a copy. -/
theorem copy_slice {o k : Nat} (h : Copy m heap dst src n) (fit : o + k ≤ n) :
    Copy m heap (dst + BitVec.ofNat 64 o) (src + BitVec.ofNat 64 o) k := fun i lt => by
  have := h (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this

/-- A slice behind another one is apart from it. -/
theorem slice_apart {o k q j : Nat} (first : o + k ≤ q) (fit : q + j ≤ 2 ^ 64) :
    Apart (a + BitVec.ofNat 64 q, j) (a + BitVec.ofNat 64 o, k) := by
  have eq : a + BitVec.ofNat 64 q = a + BitVec.ofNat 64 o + BitVec.ofNat 64 (q - o) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]
  rw [eq]
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · exact fun x hit => absurd hit (Nat.not_lt_zero _)
  · refine Apart.behind _ ?_ ?_ <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega

end BtcLean.Impl.ISA.RV64.Chain
