import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.HeapRegrant
import BtcLean.Impl.ISA.HeapRelease
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
  # A small allocator that meets the storage contract

  The storage contract leaves the allocator abstract. This model shows
  that the contract can be met. It has 1024 slots of 64 KiB. A slot holds a
  block of at most 56 KiB, followed by the size of the block. A size of
  zero means that the slot is free. Sizes are stored relative to a given
  memory, so that the arena can start with any contents.

  Checked claims:
  * The model is an allocator in the sense of the contract.
  * A request, a release and a change of size each have a result that the
    contract allows.
-/

namespace BtcLean.Impl.ISA.SlotHeap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {arena x : Word} {blank m heap : Memory} {i j k n : Nat}
  {rs : List (Word × Nat)}

/-- The address of a slot. -/
def slot (arena : Word) (i : Nat) : Word := arena + word (65536 * i)

/-- The address of the size of a slot. -/
def label (arena : Word) (i : Nat) : Word := arena + word (65536 * i + 57344)

/-- The size of the block in a slot. The record is relative to the memory
`blank`, in which every slot is free. A size out of range counts as zero. -/
def size (blank : Memory) (arena : Word) (m : Memory) (i : Nat) : Nat :=
  let kept := readLE m (label arena i) 8 - readLE blank (label arena i) 8
  if i < 1024 ∧ kept.toNat ≤ 57344 then kept.toNat else 0

/-- A byte is taken unless it is an unused byte of the arena. -/
def Taken (blank : Memory) (arena : Word) (m : Memory) (x : Word) : Prop :=
  (x - arena).toNat < 2 ^ 26 →
    (x - arena).toNat % 65536 < size blank arena m ((x - arena).toNat / 65536)

/-- The slots without a block. -/
def free (blank : Memory) (arena : Word) (m : Memory) : Finset Nat :=
  (Finset.range 1024).filter fun i => size blank arena m i = 0

theorem size_le : size blank arena m i ≤ 57344 := by
  dsimp only [size]
  split
  · rename_i h
    exact h.2
  · omega

theorem distance {d : Nat} (small : d < 2 ^ 26) : (arena + word d - arena).toNat = d := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  omega

/-- The bytes of a size are never taken. -/
theorem label_free (lt : i < 1024) (small : j < 8) :
    ¬Taken blank arena m (label arena i + word j) := by
  have at_ : label arena i + word j = arena + word (65536 * i + 57344 + j) := by
    rw [label, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  have most := size_le (blank := blank) (arena := arena) (m := m) (i := i)
  intro taken
  have := taken (by rw [at_, distance] <;> omega)
  rw [at_, distance (by omega), show (65536 * i + 57344 + j) % 65536 = 57344 + j by omega,
    show (65536 * i + 57344 + j) / 65536 = i by omega] at this
  omega

/-- Memories that agree on the bytes that are not taken have the same
sizes. -/
theorem size_same (same : ∀ x, ¬Taken blank arena m x → heap x = m x) :
    size blank arena heap = size blank arena m := by
  funext i
  by_cases lt : i < 1024
  · have read : readLE heap (label arena i) 8 = readLE m (label arena i) 8 := by
      have byte (j : Nat) (small : j < 8) := same _ (label_free (m := m) lt small)
      simp only [word] at byte
      simp only [readLE, byte 0 (by omega), byte 1 (by omega), byte 2 (by omega),
        byte 3 (by omega), byte 4 (by omega), byte 5 (by omega), byte 6 (by omega),
        byte 7 (by omega)]
    rw [size, size, read]
  · simp [size, lt]

/-- In the memory `blank` every slot is free. -/
theorem free_blank : (free m arena m).card = 1024 := by
  rw [free, Finset.filter_true_of_mem fun i _ => ?_, Finset.card_range]
  simp [size]

/-- The model as an allocator. -/
def slotHeap (ok : Word → Prop) (blank : Memory) (arena : Word) (own : ∀ i < 2 ^ 26,
    ok (arena + word i)) :
    Heap ok where
  taken := Taken blank arena
  block m a n := ∃ i < 1024, a = slot arena i ∧ 0 < n ∧ size blank arena m i = n
  room m k := k ≤ (free blank arena m).card
  room_less _ _ h := Nat.le_of_succ_le h
  usable m x h := by
    have lt : (x - arena).toNat < 2 ^ 26 := by
      by_contra far
      exact h fun near => absurd near far
    have := own _ lt
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at this
  inside m a n := by
    rintro ⟨i, lt, rfl, -, rfl⟩ j small
    have most := size_le (blank := blank) (arena := arena) (m := m) (i := i)
    have at_ : slot arena i + word j = arena + word (65536 * i + j) := by
      rw [slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
    intro _
    rw [at_, distance (by omega), show (65536 * i + j) % 65536 = j by omega,
      show (65536 * i + j) / 65536 = i by omega]
    exact small
  taken_eq m heap same := by
    funext x
    rw [Taken, Taken, size_same same]
  block_eq m heap same := by rw [size_same same]
  room_eq m heap same := by rw [free, free, size_same same]

/-- The memory with a new size in one slot. -/
def resize (blank : Memory) (arena : Word) (m : Memory) (i n : Nat) : Memory :=
  storeLE 8 m (label arena i) (word n + readLE blank (label arena i) 8)

private theorem labels_apart (one : i < 1024) (two : j < 1024) (other : j ≠ i) {b : Nat}
    (small : b < 8) : 8 ≤ (label arena j + word b - label arena i).toNat := by
  have at_ : label arena j + word b - label arena i =
      word (65536 * j + 57344 + b) - word (65536 * i + 57344) := by
    rw [label, label, BitVec.add_assoc, show word (65536 * j + 57344) + word b =
      word (65536 * j + 57344 + b) by rw [word, word, word, ← BitVec.ofNat_add],
      ← BitVec.sub_sub, BitVec.add_comm arena, BitVec.add_sub_cancel]
  rw [at_, word, word, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Only one size has changed. -/
theorem size_resize (lt : i < 1024) (small : n ≤ 57344) :
    size blank arena (resize blank arena m i n) j = if j = i then n else size blank arena m j := by
  by_cases same : j = i
  · subst same
    have value : (word n).toNat = n := by
      rw [word, BitVec.toNat_ofNat]
      omega
    rw [size, resize, Scan.read_eight, BitVec.add_sub_cancel, value, ite_eq_left ⟨lt, small⟩,
      ite_eq_left rfl]
  · rw [ite_eq_right same]
    by_cases valid : j < 1024
    · have read : readLE (resize blank arena m i n) (label arena j) 8 = readLE m (label arena j)
        8 :=
        DisjointRead.read_store (fun b le => labels_apart lt valid same le) _ _
      rw [size, size, read]
    · simp [size, valid]

/-- No taken byte has changed. -/
theorem resize_kept (lt : i < 1024) (taken : Taken blank arena m x) :
    resize blank arena m i n x = m x := by
  have far : 8 ≤ (x - label arena i).toNat := by
    by_contra near
    have back : label arena i + word (x - label arena i).toNat = x := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact label_free (m := m) lt (j := (x - label arena i).toNat) (by omega) (back ▸ taken)
  exact ite_eq_right (by omega)

end BtcLean.Impl.ISA.SlotHeap
