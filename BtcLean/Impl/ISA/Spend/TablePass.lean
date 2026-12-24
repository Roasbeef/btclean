import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # Copying records into an array with a table of pointers

  shallowCopyTx copies each input and each output into one new array and
  stores the address of the copy in a table of pointers. Both loops have the
  same shape, so this module states their invariant once.

  Checked claims:
  * One step copies its record and stores its pointer, and keeps the earlier
    records, the earlier pointers and all bytes outside the two arrays.
  * After the last step every record is a copy and every pointer leads to its
    record.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An array of records and the table of pointers to them. -/
structure TableCopy where
  /-- The array of records. -/
  rows : Word
  /-- The table of pointers. -/
  table : Word
  /-- The size of a record. -/
  width : Nat
  /-- The number of records. -/
  size : Nat
  /-- The originals. -/
  src : Nat → Word

namespace TableCopy

/-- The address of a copy. -/
def row (c : TableCopy) (j : Nat) : Word := rowAt c.rows c.width j

/-- The address of a pointer. -/
def slot (c : TableCopy) (j : Nat) : Word := c.table + word (8 * j)

/-- The two arrays. -/
def writes (c : TableCopy) : List (Word × Nat) :=
  [(c.rows, c.width * c.size), (c.table, 8 * c.size)]

/-- The arrays do not wrap or overlap, and the originals lie elsewhere. -/
structure Apart (c : TableCopy) : Prop where
  /-- The records do not wrap. -/
  rows : c.width * c.size ≤ 2 ^ 64
  /-- The table does not wrap. -/
  table : 8 * c.size ≤ 2 ^ 64
  /-- The arrays do not overlap. -/
  gap : DisjointRead c.rows (c.width * c.size) c.table (8 * c.size)
  /-- Each original lies outside both. -/
  src : ∀ j < c.size, Clear c.writes (c.src j) c.width

/-- The memory after the first j steps. -/
structure Done (c : TableCopy) (m : Memory) (j : Nat) (heap : Memory) : Prop where
  /-- Only the arrays changed. -/
  writes : Changes c.writes m heap
  /-- The visited records are copies. -/
  bytes : ∀ q < j, ∀ b < c.width, heap (c.row q + word b) = m (c.src q + word b)
  /-- The visited pointers lead to them. -/
  slots : ∀ q < j, readLE heap (c.slot q) 8 = c.row q

variable {c : TableCopy} {m heap mid : Memory} {j q n : Nat}

/-- Nothing is copied at the start. -/
theorem Done.start : c.Done m 0 m := ⟨.refl, fun _ h => by omega, fun _ h => by omega⟩

/-- A row lies in the array. -/
theorem row_in {x : Word} (fits : c.width * c.size ≤ 2 ^ 64) (lt : j < c.size)
    (off : Outside c.writes x) : Outside [(c.row j, c.width)] x := by
  intro r mem
  obtain rfl := List.mem_singleton.mp mem
  exact row_inside fits lt (off _ List.mem_cons_self)

/-- A pointer lies in the table. -/
theorem slot_in {x : Word} (fits : 8 * c.size ≤ 2 ^ 64) (lt : j < c.size)
    (off : Outside c.writes x) : Outside [(c.slot j, 8)] x := by
  intro r mem
  obtain rfl := List.mem_singleton.mp mem
  exact row_inside (base := c.table) (width := 8) fits lt (off _ (.tail _ (.head _)))

/-- A row is clear of a pointer. -/
theorem Apart.row_slot (h : c.Apart) (lt : j < c.size) (inside : q < c.size) :
    DisjointRead (c.row j) c.width (c.slot q) 8 := by
  refine (h.gap.field (8 * q) 8 (by omega)).storeField (c.width * j) c.width ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

/-- One step of the loop. -/
theorem Done.step (h : c.Done m j heap) (apart : c.Apart) (lt : j < c.size)
    (writes : Changes [(c.row j, c.width)] heap mid)
    (copied : ∀ b < c.width, mid (c.row j + word b) = heap (c.src j + word b)) :
    c.Done m (j + 1) (storeLE 8 mid (c.slot j) (c.row j)) := by
  have put : Changes [(c.slot j, 8)] mid (storeLE 8 mid (c.slot j) (c.row j)) :=
    .store (off := 0) (List.mem_singleton_self _) (by decide : 0 + 8 ≤ 8)
      (BitVec.add_zero _).symm _ _
  have still (q : Nat) (hq : q < c.size) (b : Nat) (hb : b < c.width) :
      storeLE 8 mid (c.slot j) (c.row j) (c.row q + word b) = mid (c.row q + word b) :=
    put.byte (.single (apart.row_slot hq lt).flip) hb
  refine ⟨fun x off => ?_, fun q hq b hb => ?_, fun q hq => ?_⟩
  · exact (put x (slot_in apart.table lt off)).trans
      ((writes x (row_in apart.rows lt off)).trans (h.writes x off))
  · rw [still q (by omega) b hb]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with less | rfl
    · refine Eq.trans ?_ (h.bytes q less b hb)
      exact writes.byte (.single (rows_apart apart.rows lt (by omega) (by omega))) hb
    exact (copied b hb).trans (h.writes.byte (apart.src _ lt) hb)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq with less | rfl
  · refine Eq.trans ?_ (h.slots q less)
    refine (put.read (.single ?_)).trans (writes.read (.single (apart.row_slot lt (by omega))))
    exact rows_apart (base := c.table) (width := 8) apart.table lt (by omega) (by omega)
  exact Scan.read_eight _ _ _

end TableCopy

end BtcLean.Impl.ISA.Spend
