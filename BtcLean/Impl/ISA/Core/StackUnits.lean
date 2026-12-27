import BtcLean.Impl.ISA.Core.StackRow
import BtcLean.Impl.ISA.HeapUnits

/-!
  # The storage for a copy of a stack

  A copy of a stack has one block for the headers and one for each item that
  is not empty. A long item takes several units of the room. For an empty item
  one unit is counted as well.

  Checked claims:
  * Items of at most 57,344 bytes take one unit each.
  * The units of the first items are at most those of all.
  * `longest` is the length of the longest item.
-/

namespace BtcLean.Impl.ISA.Core

variable {rows : List StackRow} {items : List (List UInt8)} {x : List UInt8} {n : Nat}

/-- The units for the bytes of the items. -/
def rowUnits (rows : List StackRow) : Nat := (rows.map fun row => units row.bytes.length).sum

/-- The units for the whole copy. -/
def stackUnits (rows : List StackRow) : Nat := rowUnits rows + units (24 * rows.length)

/-- Short items take one unit each. -/
theorem rowUnits_short (short : ∀ row ∈ rows, row.bytes.length ≤ 57344) :
    rowUnits rows = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest hyp =>
    rw [rowUnits, List.map_cons, List.sum_cons, units_one (short _ List.mem_cons_self),
      ← rowUnits, hyp fun r mem => short r (List.mem_cons_of_mem _ mem), List.length_cons,
      Nat.add_comm]

/-- A small stack of short items takes one unit for each item and one for the
headers. -/
theorem stackUnits_short (few : rows.length ≤ 2389)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 57344) : stackUnits rows = rows.length + 1 := by
  rw [stackUnits, rowUnits_short short, units_one (by omega)]

/-- The item with the number `n` and those behind it. -/
theorem rowUnits_drop (lt : n < rows.length) : rowUnits (rows.drop n) =
    rowUnits (rows.drop (n + 1)) + units rows[n].bytes.length := by
  rw [List.drop_eq_getElem_cons lt, rowUnits, List.map_cons, List.sum_cons, Nat.add_comm]
  rfl

/-- The first items and the others. -/
theorem rowUnits_take (rows : List StackRow) (n : Nat) :
    rowUnits (rows.take n) + rowUnits (rows.drop n) = rowUnits rows := by
  rw [rowUnits, rowUnits, rowUnits, ← List.sum_append, ← List.map_append, List.take_append_drop]

/-- A copy of the items before `n` and a copy of the item `n` take no more than a
copy of the stack. -/
theorem stackUnits_item (lt : n < rows.length) :
    stackUnits (rows.take n) + units rows[n].bytes.length ≤ stackUnits rows := by
  have all := rowUnits_take rows n
  rw [rowUnits_drop lt] at all
  have fewer : units (24 * (rows.take n).length) ≤ units (24 * rows.length) := by
    rw [List.length_take]
    unfold units
    omega
  unfold stackUnits
  omega

/-- Each item takes at least one unit. -/
theorem rowUnits_length (rows : List StackRow) : rows.length ≤ rowUnits rows := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rest hyp =>
    rw [rowUnits, List.map_cons, List.sum_cons, List.length_cons, ← rowUnits]
    unfold units
    omega

/-- The units for a copy of a stack with these items. -/
def witnessUnits (items : List (List UInt8)) : Nat :=
  (items.map fun x => units x.length).sum + units (24 * items.length)

/-- Only the bytes of the rows matter. -/
theorem stackUnits_items (rows : List StackRow) :
    stackUnits rows = witnessUnits (rows.map StackRow.bytes) := by
  rw [stackUnits, rowUnits, witnessUnits, List.map_map, List.length_map]
  rfl

/-- A small witness of short items takes one unit for each item and one for the
headers. -/
theorem witnessUnits_short (few : items.length ≤ 2389) (short : ∀ x ∈ items, x.length ≤ 57344) :
    witnessUnits items = items.length + 1 := by
  have each : ∀ rest : List (List UInt8), (∀ x ∈ rest, x.length ≤ 57344) →
      (rest.map fun x => units x.length).sum = rest.length := by
    intro rest short
    induction rest with
    | nil => rfl
    | cons x rest hyp =>
      rw [List.map_cons, List.sum_cons, units_one (short _ List.mem_cons_self),
        hyp fun y mem => short y (List.mem_cons_of_mem _ mem), List.length_cons, Nat.add_comm]
  rw [witnessUnits, each items short, units_one (by omega)]

/-- The number of bytes of the longest item. -/
def longest (items : List (List UInt8)) : Nat := (items.map List.length).foldr max 0

/-- No item is longer. -/
theorem le_longest (mem : x ∈ items) : x.length ≤ longest items := by
  induction items with
  | nil => simp at mem
  | cons y rest hyp =>
    change _ ≤ max y.length (longest rest)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le_max_left _ _
    · exact (hyp mem).trans (le_max_right _ _)

/-- A bound for every item is one for the longest. -/
theorem longest_le (short : ∀ x ∈ items, x.length ≤ n) : longest items ≤ n := by
  induction items with
  | nil => exact Nat.zero_le _
  | cons y rest hyp =>
    exact max_le (short y List.mem_cons_self) (hyp fun x mem =>
      short x (List.mem_cons_of_mem _ mem))

end BtcLean.Impl.ISA.Core
