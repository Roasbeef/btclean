import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.RV64.Access

/-!
  # Memory regions with permissions

  A routine works on a few regions, such as its stack and the objects of its
  arguments. Every address that it uses has a fixed distance from the start
  of one of them. These rules reduce questions about permissions, alignment
  and overlap to comparisons of distances.

  Checked claims:
  * Distances decide whether one range contains another and whether two ranges
    around the same address overlap.
  * An aligned range inside a region has the permissions of the region.
  * A range that is never written does not overlap a writable range.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span DataAccess)

/-- The program may read these bytes, and the start is a multiple of `al`. -/
structure Shown (read : Word → Prop) (al : Nat) (r : Word × Nat) : Prop where
  /-- The start of the region is aligned. -/
  aligned : r.1.toNat % al = 0
  /-- The bytes can be read. -/
  read : Span read r.1 r.2

/-- The program may read and write these bytes. -/
structure Owned (read write : Word → Prop) (al : Nat) (r : Word × Nat) : Prop extends
    Shown read al r where
  /-- The bytes can be written. -/
  write : Span write r.1 r.2

/-- The program never writes these bytes. -/
def Fixed (write : Word → Prop) (r : Word × Nat) : Prop := ∀ x, Hits r x → ¬write x

/-- The address `a` has the distance `o` from `x`. -/
def At (x o a : Word) : Prop := a = x + o

variable {x o o' a b : Word} {n k i j al : Nat} {r s u v : Word × Nat} {l : List (Word × Nat)}
  {permit read write : Word → Prop}

/-- A sum. -/
theorem At.add : At x o (x + o) := rfl

/-- A difference. -/
theorem At.sub (h : -o = o') : At x o' (x - o) := by rw [← h]; exact BitVec.sub_eq_add_neg x o

/-- An address without a distance. -/
theorem At.base : At x 0 x := (BitVec.add_zero x).symm

/-- A fixed address. -/
theorem At.lit : At 0 o o := (BitVec.zero_add o).symm

/-- The first range ends before the end of the second, and starts in it. -/
def inside (o o' : Word) (n k : Nat) : Bool := Nat.ble ((o - o').toNat + n) k

/-- Neither range starts in the other. -/
def outside (o o' : Word) (n k : Nat) : Bool :=
  Nat.ble n (o' - o).toNat && Nat.ble k (o - o').toNat

private theorem distance (x o o' : Word) : x + o - (x + o') = o - o' := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- A range around the same address is part of another. -/
theorem part_of (ha : At x o a) (hb : At x o' b) (h : (o - o').toNat + n ≤ k) :
    Part (a, n) (b, k) := by
  obtain rfl := ha
  obtain rfl := hb
  exact .offsets h

/-- The same for literal distances. -/
theorem part_at (ha : At x o a) (hb : At x o' b) (h : inside o o' n k = true) :
    Part (a, n) (b, k) := part_of ha hb (Nat.le_of_ble_eq_true h)

/-- Two ranges around the same address do not overlap. -/
theorem apart_of (ha : At x o a) (hb : At x o' b) (h : n ≤ (o' - o).toNat)
    (h' : k ≤ (o - o').toNat) : Apart (a, n) (b, k) := by
  obtain rfl := ha
  obtain rfl := hb
  intro y hit other
  have hit : (y - (x + o)).toNat < n := hit
  have other : (y - (x + o')).toNat < k := other
  rw [BitVec.toNat_sub, BitVec.toNat_add] at hit other
  rw [BitVec.toNat_sub] at h h'
  have := x.isLt
  have := y.isLt
  have := o.isLt
  have := o'.isLt
  omega

/-- The same for literal distances. -/
theorem apart_at (ha : At x o a) (hb : At x o' b) (h : outside o o' n k = true) :
    Apart (a, n) (b, k) :=
  have h := (Bool.and_eq_true _ _).mp h
  apart_of ha hb (Nat.le_of_ble_eq_true h.1) (Nat.le_of_ble_eq_true h.2)

/-- Parts of apart ranges are apart. -/
theorem apart_parts (h : Apart u v) (one : Part r u) (two : Part s v) : Apart r s :=
  (h.mono one).mono_right two

/-- The same with the ranges exchanged. -/
theorem apart_parts' (h : Apart u v) (one : Part r v) (two : Part s u) : Apart r s :=
  apart_parts h.symm one two

/-- Two entries of a list of apart ranges. -/
theorem apart_pick (h : l.Pairwise Apart) (i j : Nat) (lt : Nat.blt i j = true)
    (one : l[i]? = some r) (two : l[j]? = some s) : Apart r s := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp two
  exact List.pairwise_iff_getElem.mp h i j hi hj (Nat.blt_eq.mp lt)

/-- A range that can be written does not meet one that is never written. -/
theorem apart_fixed (h : Fixed write v) (own : Span write u.1 u.2) (one : Part r u)
    (two : Part s v) : Apart r s := by
  refine apart_parts (fun x hit other => ?_) one two
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact h _ other (own.2 i lt)

/-- A part of a permitted range is permitted unless it wraps around. -/
theorem span_inside (h : Span permit b k) (part : Part (a, n) (b, k))
    (fits : a.toNat + n ≤ 2 ^ 64) : Span permit a n := by
  refine ⟨fits, fun i lt => ?_⟩
  obtain ⟨j, lt', eq⟩ := (part _ (hits_offset lt)).offset
  exact eq ▸ h.2 j lt'

/-- A range at a distance from the start of a permitted range is permitted. -/
theorem span_of (ha : At x o a) (hb : At x o' b) (h : (o - o').toNat + n ≤ k)
    (span : Span permit b k) : Span permit a n := by
  have eq : a = b + BitVec.ofNat 64 (o - o').toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show a = x + o from ha, show b = x + o' from hb,
      BitVec.add_assoc, BitVec.add_comm o', BitVec.sub_add_cancel]
  rw [eq]
  exact span.field _ _ h

/-- The same for literal distances. -/
theorem span_at (ha : At x o a) (hb : At x o' b) (h : inside o o' n k = true)
    (span : Span permit b k) : Span permit a n := span_of ha hb (Nat.le_of_ble_eq_true h) span

/-- An address at a multiple of `n` from an aligned one is a multiple of `n`. -/
theorem aligned_of (ha : At x o a) (hb : At x o' b) (h : b.toNat % al = 0) (dvd : al % n = 0)
    (pow : 2 ^ 64 % n = 0) (o_n : (o - o').toNat % n = 0) : a.toNat % n = 0 := by
  have eq : a = b + (o - o') := by
    rw [show a = x + o from ha, show b = x + o' from hb, BitVec.add_assoc, BitVec.add_comm o',
      BitVec.sub_add_cancel]
  have one : n ∣ b.toNat := (Nat.dvd_of_mod_eq_zero dvd).trans (Nat.dvd_of_mod_eq_zero h)
  rw [eq, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero pow)]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add one (Nat.dvd_of_mod_eq_zero o_n))

/-- The conditions on literal distances for an aligned access. -/
def fits (al : Nat) (o o' : Word) (n k : Nat) : Bool :=
  inside o o' n k && Nat.beq (al % n) 0 && Nat.beq (2 ^ 64 % n) 0 && Nat.beq ((o - o').toNat % n) 0

private theorem fits_iff (h : fits al o o' n k = true) :
    (o - o').toNat + n ≤ k ∧ al % n = 0 ∧ 2 ^ 64 % n = 0 ∧ (o - o').toNat % n = 0 := by
  simp only [fits, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1.1, Nat.eq_of_beq_eq_true h.1.1.2,
    Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2⟩

/-- An aligned access inside a region. -/
theorem access_of (ha : At x o a) (hb : At x o' b) (h : (o - o').toNat + n ≤ k)
    (dvd : al % n = 0) (pow : 2 ^ 64 % n = 0) (o_n : (o - o').toNat % n = 0)
    (al_b : b.toNat % al = 0) (span : Span permit b k) : DataAccess permit a n :=
  ⟨aligned_of ha hb al_b dvd pow o_n, span_of ha hb h span⟩

/-- The same for literal distances. -/
theorem access_at (ha : At x o a) (hb : At x o' b) (h : fits al o o' n k = true)
    (al_b : b.toNat % al = 0) (span : Span permit b k) : DataAccess permit a n :=
  have h := fits_iff h
  access_of ha hb h.1 h.2.1 h.2.2.1 h.2.2.2 al_b span

/-- The conditions on literal distances for an aligned part of a region. -/
def fitsAs (al i : Nat) (o o' : Word) (n k : Nat) : Bool :=
  inside o o' n k && Nat.beq (al % i) 0 && Nat.beq (2 ^ 64 % i) 0 && Nat.beq ((o - o').toNat % i) 0

/-- An aligned part of a readable region. -/
theorem shown_at (ha : At x o a) (hb : At x o' b) (h : fitsAs al i o o' n k = true)
    (own : Shown read al (b, k)) : Shown read i (a, n) := by
  simp only [fitsAs, Bool.and_eq_true] at h
  exact ⟨aligned_of ha hb own.aligned (Nat.eq_of_beq_eq_true h.1.1.2)
    (Nat.eq_of_beq_eq_true h.1.2) (Nat.eq_of_beq_eq_true h.2), span_at ha hb h.1.1.1 own.read⟩

/-- An aligned part of a region. -/
theorem owned_at (ha : At x o a) (hb : At x o' b) (h : fitsAs al i o o' n k = true)
    (own : Owned read write al (b, k)) : Owned read write i (a, n) := by
  refine ⟨shown_at ha hb h own.toShown, ?_⟩
  simp only [fitsAs, Bool.and_eq_true] at h
  exact span_at ha hb h.1.1.1 own.write

/-- Every byte range is a part of a region that is never written if the
region contains it. -/
theorem Fixed.part (h : Fixed write s) (part : Part r s) : Fixed write r :=
  fun x hit => h x (part x hit)

end BtcLean.Impl.ISA.Symbolic
