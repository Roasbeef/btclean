import BtcLean.Impl.ISA.Changes

/-!
  # Memory with some ranges out of sight

  A caller may rely on nothing in the private data of another function. Its
  proof can then use a memory in which these bytes never change. This module
  puts fixed bytes in the private ranges.

  Checked claims:
  * `hide_changes`: the other bytes are the original ones.
  * `hide_store`: a store outside the ranges is the same store in both
    memories.
  * `Same.changes`, `Same.hidden`: changes of one memory are changes of the
    other one if the private bytes are unchanged.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

variable {rs qs : List (Word × Nat)} {m heap out blank : Memory} {a x : Word} {n : Nat}

/-- The test is a finite one. -/
instance outsideDecidable : Decidable (Outside rs x) :=
  inferInstanceAs (Decidable (∀ r ∈ rs, r.2 ≤ (x - r.1).toNat))

/-- The memory `m` with the bytes of `blank` in the ranges `rs`. -/
def hide (rs : List (Word × Nat)) (blank m : Memory) : Memory := fun x =>
  if Outside rs x then m x else blank x

/-- The ranges have the same bytes in both memories. -/
def Same (rs : List (Word × Nat)) (m heap : Memory) : Prop :=
  ∀ x, ¬Outside rs x → heap x = m x

/-- Only the ranges differ. -/
theorem hide_changes : Changes rs m (hide rs blank m) := fun _ out => ite_eq_left out

/-- The ranges have the fixed bytes. -/
theorem hide_inside (own : ¬Outside rs x) : hide rs blank m x = blank x := ite_eq_right own

/-- A read outside the ranges has the original value. -/
theorem hide_read (gap : Clear rs a n) : readLE (hide rs blank m) a n = readLE m a n :=
  hide_changes.read gap

/-- A read depends on its own bytes only. -/
theorem read_congr (same : ∀ i < n, heap (a + BitVec.ofNat 64 i) =
    m (a + BitVec.ofNat 64 i)) : readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun i lt => same i (by omega), same n (by omega)]

/-- Unchanged memory. -/
theorem Same.refl : Same rs m m := fun _ _ => rfl

/-- Two steps that keep the ranges. -/
theorem Same.trans (h : Same rs m heap) (k : Same rs heap out) : Same rs m out := fun x own =>
  (k x own).trans (h x own)

/-- Equal memory outside the ranges gives the same view. -/
theorem hide_congr (h : Changes rs m heap) : hide rs blank heap = hide rs blank m := by
  funext x
  by_cases out : Outside rs x
  · rw [hide_changes x out, hide_changes x out, h x out]
  · rw [hide_inside out, hide_inside out]

/-- A store outside the ranges. -/
theorem hide_store (gap : Clear rs a n) (v : Word) :
    storeLE n (hide rs blank m) a v = hide rs blank (storeLE n m a v) := by
  funext x
  by_cases out : Outside rs x
  · rw [hide_changes x out]
    simp only [storeLE, hide_changes x out]
  · rw [hide_inside out]
    have miss : ¬(x - a).toNat < n := fun lt => by
      refine out fun r mem => ?_
      have := gap r mem _ lt
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel]
        at this
    simp only [storeLE, ite_eq_right miss, hide_inside out]

/-- It leaves the ranges alone. -/
theorem Same.store (gap : Clear rs a n) (v : Word) : Same rs m (storeLE n m a v) := by
  intro x own
  have miss : ¬(x - a).toNat < n := fun lt => by
    refine own fun r mem => ?_
    have := gap r mem _ lt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel]
      at this
  exact ite_eq_right miss

/-- Changes that the view shows are all the changes. -/
theorem Same.changes (h : Same rs m heap)
    (view : Changes qs (hide rs blank m) (hide rs blank heap)) : Changes qs m heap := by
  intro x gap
  by_cases out : Outside rs x
  · have := view x gap
    rwa [hide_changes x out, hide_changes x out] at this
  · exact h x out

/-- The view shows no other changes. -/
theorem Changes.hidden (h : Changes qs m heap) :
    Changes qs (hide rs blank m) (hide rs blank heap) := by
  intro x gap
  by_cases out : Outside rs x
  · rw [hide_changes x out, hide_changes x out, h x gap]
  · rw [hide_inside out, hide_inside out]

/-- Changes inside the ranges do not show. -/
theorem Changes.concealed (h : Changes (qs ++ rs) m heap) :
    Changes qs (hide rs blank m) (hide rs blank heap) := by
  intro x gap
  by_cases out : Outside rs x
  · rw [hide_changes x out, hide_changes x out, h x fun r mem =>
      (List.mem_append.mp mem).elim (gap r) (out r)]
  · rw [hide_inside out, hide_inside out]

end BtcLean.Impl.ISA
