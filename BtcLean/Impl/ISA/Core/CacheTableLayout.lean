import BtcLean.Impl.ISA.Core.CacheTable
import BtcLean.Impl.ISA.ShaReply

/-!
  # The layout and the entries of the table of Core's signature cache

  The proofs do not need the order of the entries. They need that each entry
  meets a condition `P`. A call that stores an entry may move the others.

  Checked claims:
  * An entry that is written into the table and meets the condition keeps it
    for the whole table.
  * Changes of other ranges keep the entries.
-/

namespace BtcLean.Impl.ISA.Core.CacheTable

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open ShaReply (argument)

/-- The sizes and the places of the four ranges fit together. -/
structure Layout (T : CacheTable) : Prop where
  /-- There is an entry. -/
  pos : 0 < T.size
  /-- The number of entries is a positive 32-bit integer. -/
  small : T.size < 2 ^ 31
  /-- The object is aligned. -/
  even : T.place.toNat % 8 = 0
  /-- The words of the ages are aligned. -/
  round : T.epochs.toNat % 8 = 0
  /-- The entries miss the object. -/
  slotsObject : Apart T.slotRange T.object
  /-- The marks miss the object. -/
  marksObject : Apart T.markRange T.object
  /-- The ages miss the object. -/
  epochsObject : Apart T.epochRange T.object
  /-- The entries miss the marks. -/
  slotsMarks : Apart T.slotRange T.markRange
  /-- The entries miss the ages. -/
  slotsEpochs : Apart T.slotRange T.epochRange

/-- Every entry of the table meets the condition. -/
def Sound (T : CacheTable) (P : List UInt8 → Prop) (m : Memory) : Prop :=
  ∀ i < T.size, P (argument m (T.slot i) 32#64)

/-- The table has this entry. -/
def Contains (T : CacheTable) (m : Memory) (entry : List UInt8) : Prop :=
  ∃ i < T.size, argument m (T.slot i) 32#64 = entry

variable {T : CacheTable} {P : List UInt8 → Prop} {m heap : Memory} {rs : List (Word × Nat)}
  {entry : List UInt8} {k : Nat}

/-- An entry lies in the array. -/
theorem slot_part (h : T.Layout) (lt : k < T.size) : Part (T.slot k, 32) T.slotRange := by
  have small := h.small
  have value : (word (32 * k)).toNat = 32 * k := by
    rw [word, BitVec.toNat_ofNat]; omega
  exact .at_ (s := T.slotRange) (word (32 * k)) 32 (by rw [value]; dsimp only; omega)

/-- The mark of an entry lies in the array of marks. -/
theorem mark_part (h : T.Layout) (lt : k < T.size) :
    Part (T.marks + word (k / 8), 1) T.markRange := by
  have small := h.small
  have value : (word (k / 8)).toNat = k / 8 := by rw [word, BitVec.toNat_ofNat]; omega
  exact .at_ (s := T.markRange) (word (k / 8)) 1 (by rw [value]; dsimp only; omega)

/-- The word with the age of an entry lies in the array of ages. -/
theorem epoch_part (h : T.Layout) (lt : k < T.size) :
    Part (T.epochs + word (8 * (k / 64)), 8) T.epochRange := by
  have small := h.small
  have value : (word (8 * (k / 64))).toNat = 8 * (k / 64) := by
    rw [word, BitVec.toNat_ofNat]; omega
  exact .at_ (s := T.epochRange) (word (8 * (k / 64))) 8 (by rw [value]; dsimp only; omega)

/-- Two entries have no common byte. -/
theorem slot_apart (h : T.Layout) {i : Nat} (one : i < T.size) (two : k < T.size) (ne : i ≠ k) :
    DisjointRead (T.slot k) 32 (T.slot i) 32 := by
  have small := h.small
  intro j lt
  have shape : T.slot i + BitVec.ofNat 64 j - T.slot k = word (32 * i + j) - word (32 * k) := by
    rw [slot, slot, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.sub_sub,
      BitVec.add_comm T.slots, BitVec.add_sub_cancel]
  rw [shape, word, word, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The entries survive changes of other ranges. -/
theorem Sound.after (h : T.Sound P m) (l : T.Layout) (keep : Changes rs m heap)
    (miss : Clear rs T.slots (32 * T.size)) : T.Sound P heap := by
  intro i lt
  have part : Clear rs (T.slot i) 32 := fun r mem =>
    ((Apart.of_reads (r := T.slotRange) (miss r mem)).mono_right (slot_part l lt)).reads
  rw [keep.argument (len := 32#64) part]
  exact h i lt

/-- The table stays sound when one entry gets a value that meets the
condition. -/
theorem Sound.put (h : T.Sound P m) (l : T.Layout) (keep : Changes (rs ++ [(T.slot k, 32)]) m heap)
    (miss : Clear rs T.slots (32 * T.size)) (lt : k < T.size)
    (ok : P (argument heap (T.slot k) 32#64)) : T.Sound P heap := by
  intro i bound
  by_cases same : i = k
  · subst same; exact ok
  have part : Clear (rs ++ [(T.slot k, 32)]) (T.slot i) 32 := fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact ((Apart.of_reads (r := T.slotRange) (miss r mem)).mono_right (slot_part l bound)).reads
    · obtain rfl := List.mem_singleton.mp mem
      exact slot_apart l bound lt same
  rw [keep.argument (len := 32#64) part]
  exact h i bound

/-- A lookup in a sound table finds only entries that meet the condition. -/
theorem Contains.sound (h : T.Contains m entry) (all : T.Sound P m) : P entry := by
  obtain ⟨i, lt, rfl⟩ := h
  exact all i lt

/-- The table has the same entries after changes of other ranges. -/
theorem Contains.before (h : T.Contains heap entry) (l : T.Layout) (keep : Changes rs m heap)
    (miss : Clear rs T.slots (32 * T.size)) : T.Contains m entry := by
  obtain ⟨i, lt, rfl⟩ := h
  have part : Clear rs (T.slot i) 32 := fun r mem =>
    ((Apart.of_reads (r := T.slotRange) (miss r mem)).mono_right (slot_part l lt)).reads
  exact ⟨i, lt, (keep.argument (len := 32#64) part).symm⟩

/-- A lookup changes no entry. -/
theorem Layout.quietSlots (h : T.Layout) : Clear T.quiet T.slots (32 * T.size) := by
  have lock : Part T.lock T.object := .offsets (by decide)
  simp only [Clear, quiet, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨(h.slotsObject.symm.mono lock).reads, h.slotsMarks.symm.reads⟩

end BtcLean.Impl.ISA.Core.CacheTable
