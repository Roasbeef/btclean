import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.HeapRegrant
import BtcLean.Impl.ISA.HeapRelease
import Mathlib.Data.Nat.Find

/-!
  # An allocator that meets the storage contract

  The storage contract leaves the allocator abstract. This model shows
  that the contract can be met. An arena of `w` bytes starts with a table of
  sizes, followed by slots of 64 KiB, at most `2 ^ 31` of them. A block starts
  at a slot and may extend over the next ones. Its size is in the table.
  A size of zero means that no block starts at the slot. New blocks go behind
  all others. Sizes are stored relative to a given memory, so that the arena can
  start with any contents.

  Checked claims:
  * The model is an allocator in the sense of the contract.
  * In the starting memory, the room is the number of slots.
-/

namespace BtcLean.Impl.ISA.SlotHeap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {arena x : Word} {blank m heap : Memory} {i j k n w : Nat}
  {rs : List (Word × Nat)}

/-- The number of slots in an arena of `w` bytes. Each one needs eight bytes of
the table, and the table may leave up to 64 KiB unused. -/
def slots (w : Nat) : Nat := min ((w - 65536) / 65544) (2 ^ 31)

/-- The size of the table in units of 64 KiB. -/
def table (w : Nat) : Nat := slots w / 8192 + 1

/-- The table and the slots lie in the arena, and their offsets fit in a
word. -/
theorem slots_le (w : Nat) : (slots w = 0 ∨ 65536 * (table w + slots w) ≤ w) ∧
    8 * slots w ≤ 65536 * table w ∧ table w ≤ 262145 ∧ slots w ≤ 2 ^ 31 := by
  unfold table slots
  omega

/-- The address of a slot. -/
def slot (w : Nat) (arena : Word) (i : Nat) : Word := arena + word (65536 * (table w + i))

/-- The address of the size of a slot. -/
def label (arena : Word) (i : Nat) : Word := arena + word (8 * i)

/-- The size of the block that starts at a slot. The record is relative to the
memory `blank`, which has no block. A size that does not fit behind the slot
counts as zero. -/
def size (w : Nat) (blank : Memory) (arena : Word) (m : Memory) (i : Nat) : Nat :=
  let kept := readLE m (label arena i) 8 - readLE blank (label arena i) 8
  if i + units kept.toNat ≤ slots w ∧ kept.toNat ≤ largeLimit then kept.toNat else 0

/-- A byte is taken unless it is an unused byte of the arena. -/
def Taken (w : Nat) (blank : Memory) (arena : Word) (m : Memory) (x : Word) : Prop :=
  (x - arena).toNat < w →
    ∃ i, (x - slot w arena i).toNat < size w blank arena m i ∧ i < slots w

/-- The slots behind all blocks are at least `k`. -/
def Room (w : Nat) (blank : Memory) (arena : Word) (m : Memory) (k : Nat) : Prop :=
  k ≤ slots w ∧ ∀ i < slots w, 0 < size w blank arena m i →
    i + units (size w blank arena m i) + k ≤ slots w

theorem size_le : size w blank arena m i ≤ largeLimit := by
  dsimp only [size]
  split
  · rename_i h
    exact h.2
  · omega

/-- A block ends within the slots. -/
theorem size_fits (some : 0 < size w blank arena m i) :
    i + units (size w blank arena m i) ≤ slots w := by
  dsimp only [size] at some ⊢
  split at some
  · rename_i h
    rw [ite_eq_left h]
    exact h.1
  · omega

/-- The slots of a block have space for it and 8 KiB more. -/
theorem units_bytes : n + 8192 ≤ 65536 * units n := by
  unfold units
  omega

theorem distance {d : Nat} (small : d < 2 ^ 48) : (arena + word d - arena).toNat = d := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  omega

/-- The distance from a slot to a place in the arena. -/
theorem from_slot (d : Nat) (small : d < 2 ^ 48) (lt : i < slots w) :
    (arena + word d - slot w arena i).toNat =
      if 65536 * (table w + i) ≤ d then d - 65536 * (table w + i)
      else 2 ^ 64 + d - 65536 * (table w + i) := by
  have bound := slots_le w
  have at_ : arena + word d - slot w arena i = word d - word (65536 * (table w + i)) := by
    rw [slot, ← BitVec.sub_sub, BitVec.add_comm arena, BitVec.add_sub_cancel]
  rw [at_, word, word, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split <;> omega

/-- The bytes of a size are never taken. -/
theorem label_free (lt : i < slots w) (small : j < 8) :
    ¬Taken w blank arena m (label arena i + word j) := by
  have at_ : label arena i + word j = arena + word (8 * i + j) := by
    rw [label, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  have bound := slots_le w
  intro taken
  obtain ⟨q, near, valid⟩ := taken (by rw [at_, distance] <;> omega)
  have most := size_le (w := w) (blank := blank) (arena := arena) (m := m) (i := q)
  rw [at_, from_slot _ (by omega) valid, ite_eq_right (by omega)] at near
  unfold largeLimit at most
  omega

/-- Memories that agree on the bytes that are not taken have the same
sizes. -/
theorem size_same (same : ∀ x, ¬Taken w blank arena m x → heap x = m x) :
    size w blank arena heap = size w blank arena m := by
  funext i
  by_cases lt : i < slots w
  · have read : readLE heap (label arena i) 8 = readLE m (label arena i) 8 := by
      have byte (j : Nat) (small : j < 8) := same _ (label_free (m := m) lt small)
      simp only [word] at byte
      simp only [readLE, byte 0 (by omega), byte 1 (by omega), byte 2 (by omega),
        byte 3 (by omega), byte 4 (by omega), byte 5 (by omega), byte 6 (by omega),
        byte 7 (by omega)]
    rw [size, size, read]
  · have far (n : Nat) : ¬i + units n ≤ slots w := by unfold units; omega
    simp [size, far]

/-- The memory `blank` has no block. -/
theorem size_blank : size w m arena m i = 0 := by simp [size]

/-- So its room is the number of slots. -/
theorem room_blank (le : k ≤ slots w) : Room w m arena m k :=
  ⟨le, fun i _ some => by rw [size_blank] at some; omega⟩

/-- The model as an allocator. -/
def slotHeap (ok : Word → Prop) (blank : Memory) (arena : Word) (own : ∀ i < w,
    ok (arena + word i)) :
    Heap ok where
  taken := Taken w blank arena
  block m a n := ∃ i < slots w, a = slot w arena i ∧ 0 < n ∧ size w blank arena m i = n
  room := Room w blank arena
  room_less _ _ h := ⟨by have := h.1; omega, fun i lt some => by have := h.2 i lt some; omega⟩
  usable m x h := by
    have lt : (x - arena).toNat < w := by
      by_contra far
      exact h fun near => absurd near far
    have := own _ lt
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at this
  lent m a n := by
    rintro ⟨i, lt, rfl, some, rfl⟩ j small
    have fits := size_fits some
    have bytes := units_bytes (n := size w blank arena m i)
    have bound := (slots_le w).1
    have at_ : slot w arena i + word j = arena + word (65536 * (table w + i) + j) := by
      rw [slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
    rw [at_]
    exact own _ (by omega)
  inside m a n := by
    rintro ⟨i, lt, rfl, -, rfl⟩ j small _
    have most := size_le (w := w) (blank := blank) (arena := arena) (m := m) (i := i)
    unfold largeLimit at most
    refine ⟨i, ?_, lt⟩
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  taken_eq m heap same := by
    funext x
    rw [Taken, Taken, size_same same]
  block_eq m heap same := by rw [size_same same]
  room_eq m heap same := by
    funext k
    rw [Room, Room, size_same same]

/-- The memory with a new size for one slot. -/
def resize (blank : Memory) (arena : Word) (m : Memory) (i n : Nat) : Memory :=
  storeLE 8 m (label arena i) (word n + readLE blank (label arena i) 8)

private theorem labels_apart (one : i < slots w) (two : j < slots w) (other : j ≠ i) {b : Nat}
    (small : b < 8) : 8 ≤ (label arena j + word b - label arena i).toNat := by
  have bound := slots_le w
  have at_ : label arena j + word b - label arena i = word (8 * j + b) - word (8 * i) := by
    rw [label, label, BitVec.add_assoc, show word (8 * j) + word b = word (8 * j + b) by
      rw [word, word, word, ← BitVec.ofNat_add],
      ← BitVec.sub_sub, BitVec.add_comm arena, BitVec.add_sub_cancel]
  rw [at_, word, word, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Only one size has changed. -/
theorem size_resize (fits : i + units n ≤ slots w) (small : n ≤ largeLimit) :
    size w blank arena (resize blank arena m i n) j =
      if j = i then n else size w blank arena m j := by
  have lt : i < slots w := by unfold units at fits; omega
  by_cases same : j = i
  · subst same
    have value : (word n).toNat = n := by
      unfold largeLimit at small
      rw [word, BitVec.toNat_ofNat]
      omega
    rw [size, resize, Scan.read_eight, BitVec.add_sub_cancel, value, ite_eq_left ⟨fits, small⟩,
      ite_eq_left rfl]
  · rw [ite_eq_right same]
    by_cases valid : j < slots w
    · have read : readLE (resize blank arena m i n) (label arena j) 8 = readLE m (label arena j)
        8 :=
        DisjointRead.read_store (fun b le => labels_apart lt valid same le) _ _
      rw [size, size, read]
    · have far (n : Nat) : ¬j + units n ≤ slots w := by unfold units; omega
      simp [size, far]

/-- No taken byte has changed. -/
theorem resize_kept (lt : i < slots w) (taken : Taken w blank arena m x) :
    resize blank arena m i n x = m x := by
  have far : 8 ≤ (x - label arena i).toNat := by
    by_contra near
    have back : label arena i + word (x - label arena i).toNat = x := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact label_free (m := m) lt (j := (x - label arena i).toNat) (by omega) (back ▸ taken)
  exact ite_eq_right (by omega)

end BtcLean.Impl.ISA.SlotHeap
