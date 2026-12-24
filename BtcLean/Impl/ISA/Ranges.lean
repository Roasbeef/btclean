import BtcLean.Impl.ISA.StackBlock

/-!
  # Ranges as sets of addresses

  A routine changes a few slots, and its caller wants to know that they
  lie in a larger range. Membership of one address says this without
  choosing offsets.

  Checked claims:
  * A subrange given by an offset is part of the whole.
  * Changes to parts are changes to the whole.
  * Ranges with no common address leave each other's bytes alone.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The address lies in the range. -/
def Hits (r : Word × Nat) (x : Word) : Prop := (x - r.1).toNat < r.2

/-- Every address of the first range lies in the second. -/
def Part (r s : Word × Nat) : Prop := ∀ x, Hits r x → Hits s x

/-- The two ranges have no common address. -/
def Apart (r s : Word × Nat) : Prop := ∀ x, Hits r x → ¬Hits s x

variable {r s q : Word × Nat} {rs qs : List (Word × Nat)} {m heap : Memory} {x a : Word}
  {n : Nat}

/-- An address outside a list hits none of its ranges. -/
theorem outside_iff : Outside rs x ↔ ∀ r ∈ rs, ¬Hits r x := by
  simp [Outside, Hits]

/-- A range is part of itself. -/
theorem Part.refl : Part r r := fun _ h => h

/-- Parts of parts are parts. -/
theorem Part.trans (h : Part r s) (k : Part s q) : Part r q := fun x hit => k x (h x hit)

/-- A subrange at an offset is a part. -/
theorem Part.at_ (o : Word) (n : Nat) (fit : o.toNat + n ≤ s.2) : Part (s.1 + o, n) s := by
  intro x hit
  have split : x - s.1 = (x - (s.1 + o)) + o := by
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  have : (x - (s.1 + o)).toNat < n := hit
  rw [Hits, split, BitVec.toNat_add]
  omega

/-- Two slots around the same base compare by their offsets. -/
theorem Part.offsets {sp o b : Word} {k : Nat} (fit : (o - b).toNat + n ≤ k) :
    Part (sp + o, n) (sp + b, k) := by
  have := Part.at_ (s := (sp + b, k)) (o - b) n fit
  rwa [show (sp + b, k).1 + (o - b) = sp + o by
    rw [BitVec.add_assoc, BitVec.add_comm b, BitVec.sub_add_cancel]] at this

/-- Parts of ranges without common addresses have none either. -/
theorem Apart.mono (h : Apart s q) (k : Part r s) : Apart r q := fun x hit => h x (k x hit)

/-- The relation is symmetric. -/
theorem Apart.symm (h : Apart r s) : Apart s r := fun x hit other => h x other hit

/-- The same for a part of the second range. -/
theorem Apart.mono_right (h : Apart r s) (k : Part q s) : Apart r q := (h.symm.mono k).symm

/-- The byte at an offset lies in the range. -/
theorem hits_offset {i : Nat} (lt : i < n) : Hits (a, n) (a + word i) := by
  rw [Hits, BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) lt

/-- An address in a range has an offset. -/
theorem Hits.offset (h : Hits r x) : ∃ i < r.2, r.1 + word i = x :=
  ⟨(x - r.1).toNat, h, by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- No common address means that reads and stores are disjoint. -/
theorem Apart.reads (h : Apart (a, n) r) : DisjointRead a n r.1 r.2 := by
  intro i lt
  by_contra! hit
  exact h _ hit (hits_offset lt)

/-- The start of a range is a part. -/
theorem Part.head {k : Nat} (le : k ≤ n) : Part (a, k) (a, n) := fun _ hit => lt_of_lt_of_le hit le

/-- The starts of two apart ranges are disjoint. -/
theorem Apart.heads {b : Word} {k i j : Nat} (h : Apart (a, n) (b, k)) (left : i ≤ n)
    (right : j ≤ k) : DisjointRead a i b j :=
  ((h.mono (Part.head left)).symm.mono (Part.head right)).symm.reads

/-- A range at an offset is apart from the bytes before it. -/
theorem Apart.behind {k : Nat} (o : Word) (le : k ≤ o.toNat) (fit : o.toNat + n ≤ 2 ^ 64) :
    Apart (a + o, n) (a, k) := by
  intro x hit other
  have split : x - a = (x - (a + o)) + o := by rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  have one : (x - (a + o)).toNat < n := hit
  have two : (x - a).toNat < k := other
  rw [split, BitVec.toNat_add] at two
  omega

/-- Disjoint reads and stores have no common address. -/
theorem Apart.of_reads (h : DisjointRead a n r.1 r.2) : Apart (a, n) r := by
  intro x hit other
  obtain ⟨i, lt, rfl⟩ := other.offset
  exact absurd (h i lt) (not_le.mpr hit)

/-- Changes to parts are changes to the wholes. -/
theorem Changes.parts (h : Changes rs m heap) (inside : ∀ r ∈ rs, ∃ q ∈ qs, Part r q) :
    Changes qs m heap := by
  refine fun x gap => h x (outside_iff.mpr fun r mem hit => ?_)
  obtain ⟨q, own, part⟩ := inside r mem
  exact outside_iff.mp gap q own (part x hit)

/-- Slots inside larger slots around the same base are parts of them. -/
theorem spots_parts {sp : Word} {os zs : List (Word × Nat)}
    (fit : ∀ o ∈ os, ∃ z ∈ zs, (o.1 - z.1).toNat + o.2 ≤ z.2) :
    ∀ r ∈ StackBlock.spots sp os, ∃ q ∈ StackBlock.spots sp zs, Part r q := by
  intro r mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  obtain ⟨z, own', fits⟩ := fit o own
  exact ⟨(sp + z.1, z.2), List.mem_map.mpr ⟨z, own', rfl⟩, .offsets fits⟩

/-- A range apart from every listed range is clear. -/
theorem Clear.apart (h : ∀ q ∈ rs, Apart q r) : Clear rs r.1 r.2 :=
  fun q mem => (h q mem).reads

end BtcLean.Impl.ISA
