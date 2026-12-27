import BtcLean.Impl.ISA.Reflect.Cell
import BtcLean.Impl.ISA.Reflect.PlaceValid
import BtcLean.Impl.ISA.Reflect.ShapeFits

/-!
  # Symbolic memory

  The memory of a run is a list of cells for each of its ranges.

  Checked claims:
  * A successful load is permitted and returns the described value.
  * A successful store is permitted, and the new cells describe the new
    memory.
-/

namespace BtcLean.Impl.ISA.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)

/-- Element `n` of a list, or `d`. -/
def nth {α : Type} (d : α) : Nat → List α → α
  | _, [] => d
  | 0, a :: _ => a
  | n + 1, _ :: rest => nth d n rest

/-- Replace element `n` of a list. -/
def update {α : Type} (a : α) : Nat → List α → List α
  | _, [] => []
  | 0, _ :: rest => a :: rest
  | n + 1, b :: rest => b :: update a n rest

/-- A replaced element is the new one or lies outside the list. -/
theorem nth_update {α : Type} (d a : α) (i j : Nat) (l : List α) :
    nth d i (update a j l) = nth d i l ∧ i ≠ j ∨ i = j ∧ (nth d i (update a j l) = a ∨
      nth d i (update a j l) = d) := by
  induction l generalizing i j with
  | nil => cases i <;> cases j <;> simp [nth, update, eq_or_ne, or_comm]
  | cons b rest ih =>
    cases i with
    | zero => cases j <;> simp [nth, update]
    | succ i =>
      cases j with
      | zero => simp [nth, update]
      | succ j => simpa [nth, update] using ih i j

/-- The ranges have the described places and a writable range meets no other
range. -/
structure Layout (A : Assignment) (p : Permissions) (shapes : List Shape) : Prop where
  /-- Each range has its place and permissions. -/
  fits : ∀ (i : Nat) (s : Shape), shapes[i]? = some s → s.Fits A p
  /-- Stores to one range leave the others alone. -/
  apart : ∀ (i j : Nat) (s u : Shape), shapes[i]? = some s → shapes[j]? = some u → i ≠ j →
    s.writable = true → DisjointRead (s.start A) s.size (u.start A) u.size

/-- The cells of each range. -/
abbrev Cells := List (List Cell)

namespace Cells

/-- An unknown cell. -/
def unknown : Cell := .whole .top

/-- The cell at a place. -/
def get (cells : Cells) (q : Place) : Cell := nth unknown (q.offset / 8) (nth [] q.range cells)

/-- Replace the cell at a place. -/
def set (cells : Cells) (q : Place) (c : Cell) : Cells :=
  update (update c (q.offset / 8) (nth [] q.range cells)) q.range cells

/-- The cells describe the memory. -/
def Holds (t : Table) (A : Assignment) (shapes : List Shape) (m : Memory) (cells : Cells) : Prop :=
  ∀ (i : Nat) (s : Shape), shapes[i]? = some s → ∀ j, 8 * j < s.size →
    (nth unknown j (nth [] i cells)).Holds t A (readLE (s.view A m) (BitVec.ofNat 64 (8 * j)) 8)

variable {t : Table} {A : Assignment} {p : Permissions} {shapes : List Shape} {m : Memory}
  {cells : Cells} {base off width : Nat} {write : Bool} {q : Place} {s : Shape} {c : Cell}

/-- Each element of the first list fits the element of the second. -/
def fitsRow : List Cell → List Cell → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, d :: ds => match c.fits d with
    | true => fitsRow cs ds
    | false => false

/-- The second description follows from the first. -/
def fits : Cells → Cells → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, d :: ds => match fitsRow c d with
    | true => fits cs ds
    | false => false

private theorem fitsRow_nth : ∀ {c d : List Cell} (_ : fitsRow c d = true) (j : Nat),
    (nth unknown j c).fits (nth unknown j d) = true ∨ nth unknown j d = unknown
  | _, [], _, j => .inr (by cases j <;> rfl)
  | [], _ :: _, h, _ => by contradiction
  | c :: cs, d :: ds, h, j => by
    unfold fitsRow at h
    split at h
    · cases j with
      | zero => exact .inl ‹_›
      | succ j => exact fitsRow_nth h j
    · contradiction

/-- Weaker cells of one range. -/
theorem fitsRow_holds {c d : List Cell} (h : fitsRow c d = true) (j : Nat) {w : Word}
    (held : (nth unknown j c).Holds t A w) : (nth unknown j d).Holds t A w := by
  rcases fitsRow_nth h j with fit | top
  · exact Cell.fits_holds fit held
  · rw [top]
    trivial

private theorem fits_nth : ∀ {c d : Cells} (_ : fits c d = true) (i : Nat),
    fitsRow (nth [] i c) (nth [] i d) = true
  | _, [], _, i => by cases i <;> (unfold nth fitsRow; rfl)
  | [], _ :: _, h, _ => by contradiction
  | c :: cs, d :: ds, h, i => by
    unfold fits at h
    split at h
    · cases i with
      | zero => assumption
      | succ i => exact fits_nth h i
    · contradiction

/-- Weaker cells fit the same memory. -/
theorem fits_holds {cells' : Cells} (h : cells.fits cells' = true)
    (held : cells.Holds t A shapes m) : cells'.Holds t A shapes m := by
  intro i s range j inside
  rcases fitsRow_nth (fits_nth h i) j with fit | top
  · exact Cell.fits_holds fit (held i s range j inside)
  · rw [top]
    trivial

/-- The bytes around a place. -/
def around (A : Assignment) (s : Shape) (m : Memory) (q : Place) : Word :=
  readLE (s.view A m) (BitVec.ofNat 64 (8 * (q.offset / 8))) 8

/-- The cell at a valid place describes the bytes around it. -/
theorem get_holds (held : cells.Holds t A shapes m) (pos : 0 < width)
    (valid : Place.Valid shapes base off width write q s) :
    (cells.get q).Holds t A (around A s m q) :=
  held _ s valid.range _ (by have := valid.bound; omega)

/-- The offset inside a cell. -/
private theorem split_offset (q : Place) : BitVec.ofNat 64 q.offset =
    BitVec.ofNat 64 (8 * (q.offset / 8)) + BitVec.ofNat 64 (q.offset % 8) := by
  rw [← BitVec.ofNat_add, Nat.div_add_mod]

/-- An access at a valid place is permitted. -/
theorem access (layout : Layout A p shapes)
    (valid : Place.Valid shapes base off width write q s) :
    DataAccess p.readable (s.start A + BitVec.ofNat 64 q.offset) width ∧
      (write = true → DataAccess p.writable (s.start A + BitVec.ofNat 64 q.offset) width) :=
  have fits := layout.fits _ _ valid.range
  ⟨Shape.Fits.access fits.readable fits.aligned valid.bound valid.align valid.part,
    fun w => Shape.Fits.access (fits.writable (valid.writable w)) fits.aligned valid.bound
      valid.align valid.part⟩

/-- A read at a valid place is a read near its cell. -/
theorem read_around (valid : Place.Valid shapes base off width write q s) :
    readLE m (s.start A + BitVec.ofNat 64 q.offset) width =
      readLE (s.view A m) (BitVec.ofNat 64 (8 * (q.offset / 8)) +
        BitVec.ofNat 64 (q.offset % 8)) width := by
  rw [← split_offset]
  exact (Shape.read_view valid.bound).symm

private theorem apart_offsets {a b width : Nat} (bound : 8 * (b / 8) + 8 ≤ 2 ^ 64)
    (other : a ≠ b / 8) (small : 8 * a + 8 ≤ 2 ^ 64) (part : b % 8 + width ≤ 8) :
    DisjointRead (BitVec.ofNat 64 b) width (BitVec.ofNat 64 (8 * a)) 8 := by
  intro j lt
  rw [← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := 8 * a + j) (by omega)]
  omega

/-- A store at a valid place changes one cell. -/
theorem set_holds (layout : Layout A p shapes) (held : cells.Holds t A shapes m) (v : Word)
    (valid : Place.Valid shapes base off width true q s) (pos : 0 < width)
    (part : q.offset % 8 + width ≤ 8)
    (new : c.Holds t A (readLE (storeLE width (s.view A m)
      (BitVec.ofNat 64 (8 * (q.offset / 8)) + BitVec.ofNat 64 (q.offset % 8)) v)
        (BitVec.ofNat 64 (8 * (q.offset / 8))) 8)) :
    (cells.set q c).Holds t A shapes
      (storeLE width m (s.start A + BitVec.ofNat 64 q.offset) v) := by
  have size := Nat.le_trans (Nat.le_add_left _ _) (layout.fits _ _ valid.range).readable.1
  have bound := valid.bound
  intro i u range j inside
  rw [← split_offset] at new
  have fits := Nat.le_trans (Nat.le_add_left _ _) (layout.fits _ _ range).readable.1
  rcases nth_update [] (update c (q.offset / 8) (nth [] q.range cells)) i q.range cells with
    ⟨old, ne⟩ | ⟨rfl, eq⟩
  · rw [set, old, Shape.store_other v bound
      (layout.apart _ _ _ _ valid.range range (Ne.symm ne) (valid.writable rfl))]
    exact held i u range j inside
  · obtain rfl : s = u := Option.some.inj (valid.range.symm.trans range)
    rw [Shape.store_view v bound size pos, set]
    rcases eq with eq | eq
    · rw [eq]
      rcases nth_update unknown c j (q.offset / 8) (nth [] q.range cells) with
        ⟨old, ne⟩ | ⟨rfl, eq⟩
      · rw [old, (apart_offsets (by omega) ne (by omega) part).read_store]
        exact held _ _ range j inside
      · rcases eq with eq | eq
        · rw [eq]
          exact new
        · rw [eq]
          trivial
    · rw [eq]
      cases j <;> trivial

end Cells

end BtcLean.Impl.ISA.Reflect
