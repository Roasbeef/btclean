import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.RV64.Chain.Model.Take

/-!
  # Linked lists in the simple program

  The simple library uses a linked list for each map of btcd's block index. An
  entry has a key of up to 32 bytes, a pointer to the next entry and a value of
  eight bytes. The first word of a map points to its newest entry. The pointer is
  zero at the end of the list.

  Checked claims:
  * `Links.same`: only the entries of the list matter.
  * `Links.unique`: the memory determines the list.
  * `push_grows`, `push_fresh`, `push_key`, `push_word`, `push_first`, `push_second`,
    `push_old` and `push_same`: the memory with one more entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The list from `a` on has entries at these addresses. All of them satisfy
`ok`. -/
def Links (m : Memory) (ok : Word → Prop) : Word → List Word → Prop
  | a, [] => a = 0#64
  | a, x :: rest => a = x ∧ x ≠ 0#64 ∧ ok x ∧ Links m ok (readLE m (x + 32#64) 8) rest

/-- An entry at `a` lies in the ranges `ms` and does not meet the header `q`. The
value has a range of its own, because the caller writes it. -/
structure Entry (ms : List (Word × Nat)) (q : Word × Nat) (a : Word) : Prop where
  /-- It has six words. -/
  shown : Shown access.readable 8 (a, 48)
  /-- The key and the pointer. -/
  first : ∃ s ∈ ms, Part (a, 40) s
  /-- The value. -/
  second : ∃ s ∈ ms, Part (a + 40#64, 8) s
  /-- It does not meet the header. -/
  off : Apart q (a, 48)

variable {serve : Word → State → State} {m m' : Memory} {ok ok' : Word → Prop} {a p x sp : Word}
  {l l' : List Word} {ms ms' rs old : List (Word × Nat)} {q : Word × Nat} {g : Nat → BitVec 8}

/-- A part of a range at an offset. -/
theorem part_at {i j n : Nat} (le : i + j ≤ n) (small : n < 2 ^ 64) :
    Part (a + BitVec.ofNat 64 i, j) (a, n) := fun x hit => by
  have hit : (x - (a + BitVec.ofNat 64 i)).toNat < j := hit
  change (x - a).toNat < n
  bv_omega

/-- The first bytes of a range. -/
theorem first_part {j n : Nat} (le : j ≤ n) : Part (a, j) (a, n) := fun _ hit =>
  lt_of_lt_of_le hit le

/-- All entries have the property. -/
theorem Links.all (h : Links m ok a l) : ∀ x ∈ l, ok x := by
  induction l generalizing a with
  | nil => exact fun _ mem => by cases mem
  | cons y l ih => exact List.forall_mem_cons.mpr ⟨h.2.2.1, ih h.2.2.2⟩

/-- Only the entries matter. -/
theorem Links.same (h : Links m ok a l) (same : ∀ x, ok x → ok' x ∧ Same (x, 48) m m') :
    Links m' ok' a l := by
  induction l generalizing a with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨at_, some, one, rest⟩ := h
    obtain ⟨one', eq⟩ := same y one
    refine ⟨at_, some, one', ?_⟩
    rw [eq.read (part_at (i := 32) (j := 8) (by decide) (by decide))]
    exact ih rest

/-- The memory determines the list. -/
theorem Links.unique (h : Links m ok a l) (h' : Links m ok' a l') : l = l' := by
  induction l generalizing a l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y l' => exact absurd (h'.1.symm.trans h) h'.2.1
  | cons x l ih =>
    cases l' with
    | nil => exact absurd (h.1.symm.trans h') h.2.1
    | cons y l' =>
      obtain rfl := h.1.symm.trans h'.1
      rw [ih h.2.2.2 h'.2.2.2]

/-- Bytes of an entry belong to its ranges. -/
theorem Entry.inside (h : Entry ms q a) (hit : Hits (a, 48) x) : ∃ s ∈ ms, Hits s x := by
  by_cases low : Hits (a, 40) x
  · obtain ⟨s, mem, part⟩ := h.first
    exact ⟨s, mem, part x low⟩
  · obtain ⟨s, mem, part⟩ := h.second
    refine ⟨s, mem, part x ?_⟩
    have hit : (x - a).toNat < 48 := hit
    have low : ¬(x - a).toNat < 40 := low
    change (x - (a + 40#64)).toNat < 8
    bv_omega

/-- Two memories that agree on the ranges agree on an entry. -/
theorem Entry.same (h : Entry ms q a) (same : ∀ s ∈ ms, Same s m m') : Same (a, 48) m m' :=
  fun x hit => by
    obtain ⟨s, mem, own⟩ := h.inside hit
    exact same s mem x own

/-- They agree on the key. -/
theorem key_same (same : Same (a, 48) m m') : keyAt m' a 32 = keyAt m a 32 :=
  List.map_congr_left fun i mem => by
    have := List.mem_range.mp mem
    exact same _ (hits_offset (by omega))

/-- An entry in other ranges. -/
theorem Entry.wider (h : Entry ms q a) (sub : ∀ s ∈ ms, s ∈ ms') : Entry ms' q a :=
  { h with
    first := h.first.imp fun s h => ⟨sub s h.1, h.2⟩
    second := h.second.imp fun s h => ⟨sub s h.1, h.2⟩ }

/-- The bytes of a new entry: the key `g`, the first pointer of the map and a
zero. -/
def entry (m : Memory) (p : Word) (g : Nat → BitVec 8) (i : Nat) : BitVec 8 :=
  if i < 32 then g i else if i < 40 then m (p + BitVec.ofNat 64 (i - 32)) else 0

/-- The memory with one more entry. -/
def push (m : Memory) (p : Word) (g : Nat → BitVec 8) : Memory :=
  storeLE 8 (take m 48 (entry m p g)) p (next m)

/-- The header of a map is in use, and the program may write it. -/
def Header (m : Memory) (p : Word) : Prop :=
  ∀ x, Hits (p, 8) x → heap.live m x ∧ ¬heap.records x ∧ access.writable x

private theorem push_changes : Changes [(p, 8)] (take m 48 (entry m p g)) (push m p g) :=
  changes_store .refl (fun _ => id) (.head _) _

/-- One more entry is a step of the library. -/
theorem push_grows (room : 48 ≤ heap.room m) (header : Header m p)
    (mine : ∃ s ∈ rs, Part (p, 8) s) : Grows sp rs 48 m (push m p g) := by
  refine (take_grows (n := 48) room).trans (d := 0) (.writes push_changes ?_ ?_)
  · rintro s (_ | ⟨_, mem⟩) x hit
    · exact ⟨(header x hit).2.2, (header x hit).2.1⟩
    · cases mem
  · obtain ⟨t, own, part⟩ := mine
    rintro s (_ | ⟨_, mem⟩) x hit _ off
    · exact outside_iff.mp off t own (part x hit)
    · cases mem

/-- The entry is new. -/
theorem push_fresh (room : 48 ≤ heap.room m) (header : Header m p) :
    Fresh (program serve) m (push m p g) old (next m, 48) := fun x hit => by
  have := take_fresh (serve := serve) (f := entry m p g) (old := old) (n := 48) room x hit
  refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
  change heap.live _ x
  rw [(view_changes (push_changes (g := g)) ?_).1]
  · exact this.2.2.1
  · rintro s (_ | ⟨_, mem⟩) x hit
    · exact (header x hit).2.1
    · cases mem

/-- All bytes in use outside the header stay the same. -/
theorem push_old (room : 48 ≤ heap.room m) (live : heap.live m x) (plain : ¬heap.records x)
    (off : ¬Hits (p, 8) x) : push m p g x = m x :=
  (ite_eq_right off).trans ((take_grows (n := 48) (sp := x) (rs := []) room).kept x
    ⟨live, plain, .inr le_rfl⟩ fun _ mem => by cases mem)

/-- So do the older entries. -/
theorem push_same (room : 48 ≤ heap.room m) {n : Nat} (eight : 8 ≤ n)
    (used : ∀ s ∈ ms, ∀ x, Hits s x → heap.live m x ∧ ¬heap.records x) (h : Entry ms (p, n) a) :
    Same (a, 48) m (push m p g) := fun x hit => by
  obtain ⟨s, mem, own⟩ := h.inside hit
  obtain ⟨live, plain⟩ := used s mem x own
  exact push_old room live plain fun other => h.off x (lt_of_lt_of_le other eight) hit

/-- The new entry does not meet the header. -/
theorem push_apart (room : 48 ≤ heap.room m) {n : Nat}
    (header : ∀ x, Hits (p, n) x → heap.live m x) : Apart (p, n) (next m, 48) :=
  fun x hit other => by
    obtain ⟨_, mem, _⟩ := (take_fresh (serve := fun _ => id) (f := fun _ => 0) (n := 48) room
      (old := []) x other).2.2.2 (header x hit)
    cases mem

/-- The first word of the map points to the new entry. -/
theorem push_first : readLE (push m p g) p 8 = next m := read_eight _ _ _

/-- The bytes of the new entry. -/
theorem push_byte (room : 48 ≤ heap.room m) (header : Header m p) {i : Nat} (lt : i < 48) :
    push m p g (next m + BitVec.ofNat 64 i) = entry m p g i :=
  (ite_eq_right fun other => push_apart room (fun x hit => (header x hit).1) _ other
    (hits_offset lt)).trans (take_byte (n := 48) room lt)

/-- The key of the new entry. -/
theorem push_key (room : 48 ≤ heap.room m) (header : Header m p) :
    keyAt (push m p g) (next m) 32 = (List.range 32).map g :=
  List.map_congr_left fun i mem => by
    have := List.mem_range.mp mem
    rw [push_byte room header (by omega), entry, ite_eq_left this]

/-- A key that is one word. -/
theorem push_word {w : Word} (room : 48 ≤ heap.room m) (header : Header m p) :
    readLE (push m p fun i => w.extractLsb' (8 * i) 8) (next m) 8 = w := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := push_byte (g := fun i => w.extractLsb' (8 * i) 8) (i := i / 8) room header (by omega)
  rw [readLE_bit _ _ (by decide), decide_eq_true (by omega), Bool.true_and, Tokenizer.word, this,
    entry, ite_eq_left (by omega), BitVec.getLsbD_extractLsb',
    decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.div_add_mod]

/-- The new entry points to the older ones. -/
theorem push_second (room : 48 ≤ heap.room m) (header : Header m p) :
    readLE (push m p g) (next m + 32#64) 8 = readLE m p 8 := read_copied fun i lt => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, push_byte room header (by omega), entry,
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The address of a new entry is not zero. -/
theorem next_some : next m ≠ 0#64 := fun eq => by
  have := used_le m
  have := congrArg BitVec.toNat eq
  rw [next, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-- The new entry is one of the map. -/
theorem push_entry (room : 48 ≤ heap.room m) {n : Nat}
    (header : ∀ x, Hits (p, n) x → heap.live m x) (first : ∃ s ∈ ms, Part (next m, 40) s)
    (second : ∃ s ∈ ms, Part (next m + 40#64, 8) s) : Entry ms (p, n) (next m) where
  shown := (take_owned (n := 48) 8 rfl room).toShown
  first := first
  second := second
  off := push_apart room header

end BtcLean.Impl.ISA.RV64.Chain.Model
