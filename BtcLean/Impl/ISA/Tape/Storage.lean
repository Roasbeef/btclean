import BtcLean.Impl.ISA.Tape.Slot

/-!
  # Symbolic memory

  The memory of a run is a list of slots for each of its ranges.

  Checked claims:
  * A load returns the described value.
  * After a store the new slots describe the new memory.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Reflect (nth update nth_update Shape Place Layout)

/-- The slots of each range. -/
abbrev Slots := List (List Slot)

namespace Slots

/-- The slot at a place. -/
def get (slots : Slots) (q : Place) : Slot := nth .unknown (q.offset / 8) (nth [] q.range slots)

/-- Replace the slot at a place. -/
def set (slots : Slots) (q : Place) (s : Slot) : Slots :=
  update (update s (q.offset / 8) (nth [] q.range slots)) q.range slots

/-- The slots describe the memory. -/
def Holds (W : World) (t : Log) (shapes : List Shape) (m : Memory) (slots : Slots) : Prop :=
  ∀ (i : Nat) (s : Shape), shapes[i]? = some s → ∀ j, 8 * j < s.size →
    (nth .unknown j (nth [] i slots)).Holds W t
      (readLE (s.view W.place m) (BitVec.ofNat 64 (8 * j)) 8)

/-- Load some bytes from a place. -/
def load (t : Log) (slots : Slots) (q : Place) (width : Nat) : Log × Content :=
  (slots.get q).load t (q.offset % 8) width

/-- Store some bytes to a place. -/
def store (t : Log) (slots : Slots) (q : Place) (width : Nat) (c : Content) : Log × Slots :=
  Log.next ((slots.get q).store t (q.offset % 8) width c) fun t s =>
    s.force fun s => (t, slots.set q s)

variable {W : World} {t t' : Log} {p : Permissions} {shapes : List Shape} {m : Memory}
  {slots : Slots} {base off width : Nat} {write : Bool} {q : Place} {s : Shape} {c : Content}
  {v : Word}

/-- Each slot of the first list fits the slot of the second. -/
def fitsRow : List Slot → List Slot → Bool
  | _, [] => true
  | [], d :: ds => match Slot.unknown.fits d with
    | true => fitsRow [] ds
    | false => false
  | c :: cs, d :: ds => match c.fits d with
    | true => fitsRow cs ds
    | false => false

/-- The second description follows from the first. -/
def fits : Slots → Slots → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, d :: ds => match fitsRow c d with
    | true => fits cs ds
    | false => false

private theorem unknown_nth (j : Nat) : nth Slot.unknown j [] = .unknown := by cases j <;> rfl

theorem unknown_holds : Slot.unknown.Holds W t v := Slot.empty_holds (by decide)

private theorem fitsRow_nth : ∀ {c d : List Slot} (_ : fitsRow c d = true) (j : Nat),
    (nth .unknown j c).fits (nth .unknown j d) = true ∨ nth .unknown j d = .unknown
  | _, [], _, j => .inr (unknown_nth j)
  | [], d :: ds, h, j => by
    unfold fitsRow at h
    split at h
    · cases j with
      | zero => exact .inl ‹_›
      | succ j =>
        rw [unknown_nth]
        have := fitsRow_nth h j
        rwa [unknown_nth] at this
    · contradiction
  | c :: cs, d :: ds, h, j => by
    unfold fitsRow at h
    split at h
    · cases j with
      | zero => exact .inl ‹_›
      | succ j => exact fitsRow_nth h j
    · contradiction

private theorem fits_nth : ∀ {c d : Slots} (_ : fits c d = true) (i : Nat),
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

/-- Weaker slots fit the same memory. -/
theorem fits_holds {slots' : Slots} (h : slots.fits slots' = true)
    (held : slots.Holds W t shapes m) : slots'.Holds W t shapes m := by
  intro i s range j inside
  rcases fitsRow_nth (fits_nth h i) j with fit | top
  · exact Slot.fits_holds fit (held i s range j inside)
  · rw [top]
    exact unknown_holds

/-- The description fits in a longer log. -/
theorem Holds.later (h : slots.Holds W t shapes m) (more : t.Extends W.calls W.inputs t') :
    slots.Holds W t' shapes m := fun i s range j inside => (h i s range j inside).later more

/-- The bytes around a place. -/
def around (W : World) (s : Shape) (m : Memory) (q : Place) : Word :=
  readLE (s.view W.place m) (BitVec.ofNat 64 (8 * (q.offset / 8))) 8

/-- The slot at a place describes the bytes around it. -/
theorem get_holds (held : slots.Holds W t shapes m) (pos : 0 < width)
    (valid : Place.Inside shapes base off width write q s) :
    (slots.get q).Holds W t (around W s m q) :=
  held _ s valid.range _ (by have := valid.bound; omega)

private theorem split_offset (q : Place) : BitVec.ofNat 64 q.offset =
    BitVec.ofNat 64 (8 * (q.offset / 8)) + BitVec.ofNat 64 (q.offset % 8) := by
  rw [← BitVec.ofNat_add, Nat.div_add_mod]

/-- A load returns the bytes of the memory. -/
theorem load_gives (sound : t.Sound W.inputs) (held : slots.Holds W t shapes m) (pos : 0 < width)
    (valid : Place.Inside shapes base off width write q s) (part_ : q.offset % 8 + width ≤ 8) :
    Content.Gives W t (slots.load t q width)
      (readLE m (s.start W.place + BitVec.ofNat 64 q.offset) width) := by
  have found := Slot.load_gives sound (get_holds held pos valid) part_ pos
  rwa [around, ← read_part part_, ← split_offset, Shape.read_view valid.bound] at found

private theorem apart_offsets {a b width : Nat} (bound : 8 * (b / 8) + 8 ≤ 2 ^ 64)
    (other : a ≠ b / 8) (small : 8 * a + 8 ≤ 2 ^ 64) (part : b % 8 + width ≤ 8) :
    DisjointRead (BitVec.ofNat 64 b) width (BitVec.ofNat 64 (8 * a)) 8 := by
  intro j lt
  rw [← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := 8 * a + j) (by omega)]
  omega

/-- A store inside a range changes one slot. -/
theorem set_holds {c : Slot} (layout : Layout W.place p shapes)
    (held : slots.Holds W t shapes m) (v : Word)
    (valid : Place.Inside shapes base off width true q s) (pos : 0 < width)
    (part : q.offset % 8 + width ≤ 8)
    (new : c.Holds W t (readLE (storeLE width (s.view W.place m)
      (BitVec.ofNat 64 (8 * (q.offset / 8)) + BitVec.ofNat 64 (q.offset % 8)) v)
        (BitVec.ofNat 64 (8 * (q.offset / 8))) 8)) :
    (slots.set q c).Holds W t shapes
      (storeLE width m (s.start W.place + BitVec.ofNat 64 q.offset) v) := by
  have size := Nat.le_trans (Nat.le_add_left _ _) (layout.fits _ _ valid.range).readable.1
  have bound := valid.bound
  intro i u range j inside
  rw [← split_offset] at new
  have fits := Nat.le_trans (Nat.le_add_left _ _) (layout.fits _ _ range).readable.1
  rcases nth_update [] (update c (q.offset / 8) (nth [] q.range slots)) i q.range slots with
    ⟨old, ne⟩ | ⟨rfl, eq⟩
  · rw [set, old, Shape.store_other v bound
      (layout.apart _ _ _ _ valid.range range (Ne.symm ne) (valid.writable rfl))]
    exact held i u range j inside
  · obtain rfl : s = u := Option.some.inj (valid.range.symm.trans range)
    rw [Shape.store_view v bound size pos, set]
    rcases eq with eq | eq
    · rw [eq]
      rcases nth_update .unknown c j (q.offset / 8) (nth [] q.range slots) with
        ⟨old, ne⟩ | ⟨rfl, eq⟩
      · rw [old, (apart_offsets (by omega) ne (by omega) part).read_store]
        exact held _ _ range j inside
      · rcases eq with eq | eq
        · rw [eq]
          exact new
        · rw [eq]
          exact unknown_holds
    · rw [eq, unknown_nth]
      exact unknown_holds

/-- The slots after a store describe the new memory. -/
theorem store_gives (layout : Layout W.place p shapes) (sound : t.Sound W.inputs)
    (held : slots.Holds W t shapes m) (new : c.Holds W t v) (pos : 0 < width)
    (valid : Place.Inside shapes base off width true q s) (part : q.offset % 8 + width ≤ 8) :
    t.Extends W.calls W.inputs (slots.store t q width c).1 ∧
      (slots.store t q width c).1.Sound W.inputs ∧
      (slots.store t q width c).2.Holds W (slots.store t q width c).1 shapes
        (storeLE width m (s.start W.place + BitVec.ofNat 64 q.offset) v) := by
  obtain ⟨more, sound', slot⟩ := Slot.store_gives sound (get_holds held pos valid) new part pos
  unfold store Log.next
  generalize (slots.get q).store t (q.offset % 8) width c = r at more sound' slot ⊢
  obtain ⟨t1, d⟩ := r
  dsimp only at more sound' slot ⊢
  rw [Slot.force_eq]
  exact ⟨more, sound', set_holds layout (held.later more) v valid pos part slot⟩

theorem load_grows : t.Grows (slots.load t q width).1 := Slot.load_grows

theorem store_grows : t.Grows (slots.store t q width c).1 := by
  refine .next Slot.store_grows ?_
  rw [Slot.force_eq]
  exact .refl

end Slots

end BtcLean.Impl.ISA.Tape
