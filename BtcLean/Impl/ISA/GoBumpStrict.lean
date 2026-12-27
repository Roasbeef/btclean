import BtcLean.Impl.ISA.GoBumpAlloc

/-!
  # The bump allocator, with room only while its records are valid

  Some proofs need a valid assertion cache in every memory that has room. The
  view of this module has room only if all records of the allocator hold the
  values that its calls write.

  Checked claims:
  * A call that writes the records leaves them valid.
  * Every memory with room has a valid cache.
  * The effect of a call is the same for both views.
-/

namespace BtcLean.Impl.ISA.GoBump

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {C : GoAssert} {A : GoBump C} {p : Permissions} {m out : Memory} {x sp : Word}
  {n k cost : Nat} {rs : List (Word × Nat)}

/-- The records hold the values that a call writes. -/
def Valid (A : GoBump C) (m : Memory) : Prop :=
  ∀ x, A.Record x → m x = A.settle m (A.used m) x

/-- A byte of a memory with new records is either fixed or unchanged. -/
private theorem settle_byte (A : GoBump C) (k : Nat) (x : Word) :
    (∃ c, ∀ m, A.settle m k x = c) ∨ ∀ m, A.settle m k x = m x := by
  have store {f : Memory → Memory} (a v : Word)
      (h : (∃ c, ∀ m, f m x = c) ∨ ∀ m, f m x = m x) :
      (∃ c, ∀ m, storeLE 8 (f m) a v x = c) ∨ ∀ m, storeLE 8 (f m) a v x = m x := by
    simp only [storeLE]
    split
    · exact .inl ⟨_, fun _ => rfl⟩
    · exact h
  exact store _ _ (store _ _ (store _ _ (store _ _ (store _ _ (store (f := id) _ _
    (.inr fun _ => rfl))))))

/-- A read of the counter depends only on the records. -/
private theorem used_same (same : ∀ x, A.Record x → out x = m x) : A.used out = A.used m := by
  have eq := (A.heap.view m out same).2
  have low : A.used m ≤ A.size := min_le_left _ _
  have high : A.used out ≤ A.size := min_le_left _ _
  change 8 * (A.size - A.used out) = 8 * (A.size - A.used m) at eq
  omega

private theorem used_settle (small : k ≤ A.size) : A.used (A.settle m k) = k := by
  have := A.stop
  rw [used, (A.settle_read m k).1, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- New records are valid. -/
theorem valid_settle (small : k ≤ A.size) (same : ∀ x, A.Record x → out x = A.settle m k x) :
    A.Valid out := by
  intro x mine
  rw [used_same same, used_settle small]
  rcases A.settle_byte k x with ⟨c, fixed⟩ | keep
  · rw [same x mine, fixed, fixed]
  · rw [keep]

/-- Valid records stay valid while they are unchanged. -/
theorem Valid.same (h : A.Valid m) (same : ∀ x, A.Record x → out x = m x) : A.Valid out :=
  valid_settle (min_le_left _ _) fun x mine => (same x mine).trans (h x mine)

/-- An allocation leaves the records valid. -/
theorem valid_take {f : Nat → BitVec 8} (room : (n + 7) / 8 ≤ A.size - A.used m) :
    A.Valid (A.take m n f) := by
  have low : A.used m ≤ A.size := min_le_left _ _
  refine valid_settle (m := m) (k := A.used m + (n + 7) / 8) (by omega) fun x mine => ?_
  have stop := A.stop
  have order := A.order
  have at_ : (A.top m).toNat = A.low + 8 * A.used m := by
    rw [top, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold take
  rw [ite_eq_right]
  have := x.isLt
  unfold Record at mine
  rw [BitVec.toNat_sub, at_]
  omega

open Classical in
/-- The view of the allocator that has room only while the records are
valid. -/
noncomputable def strict (A : GoBump C) : GoHeap where
  records := A.Record
  live := A.heap.live
  room m := if A.Valid m then A.heap.room m else 0
  charge := A.heap.charge
  floor := A.floor
  marks := A.marks
  routine := A.routine
  self := A.heap.self
  nil := A.heap.nil
  view m out same := by
    refine ⟨(A.heap.view m out same).1, ?_⟩
    have valid : A.Valid out ↔ A.Valid m :=
      ⟨fun h => h.same fun x mine => (same x mine).symm, fun h => h.same same⟩
    simp only [valid, (A.heap.view m out same).2]

/-- Every memory with room has valid records. -/
theorem valid_of_room (room : 0 < A.strict.room m) : A.Valid m := by
  by_contra no
  exact absurd (ite_eq_right no) (Nat.ne_of_gt room)

/-- Valid records make the room of both views equal. -/
theorem strict_room (h : A.Valid m) : A.strict.room m = A.heap.room m := by
  simp only [strict, h, ite_true]

private theorem probe_strict {b j : Word} : ∀ {n : Nat} {t : Word},
    C.Probe p A.strict m b j n t ↔ C.Probe p A.heap m b j n t
  | 0, _ => Iff.rfl
  | _ + 1, _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl probe_strict))

/-- Both views agree on valid caches. -/
theorem cached_strict : C.Cached p A.strict m ↔ C.Cached p A.heap m :=
  forall_congr' fun _ => forall_congr' fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun _ => probe_strict))

open Classical in
/-- The room of this view is at most the room of the other one. -/
theorem strict_le : A.strict.room m ≤ A.heap.room m := by
  change (if _ then _ else _) ≤ _
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- Every memory with room has a valid cache. -/
theorem strict_cached (read : ∀ x, A.Record x → p.readable x) (room : 0 < A.strict.room m) :
    C.Cached p A.strict m :=
  cached_strict.mpr ((A.settled (p := p) (m := m) (k := A.used m) read).1.same
    (valid_of_room room))

/-- An effect on one view is an effect on the other one if valid records stay
valid. -/
theorem strict_effect (h : GoEffect p C A.heap sp rs cost m out)
    (valid : A.Valid m → A.Valid out) : GoEffect p C A.strict sp rs cost m out where
  grown := ⟨h.grown.live, by
    by_cases yes : A.Valid m
    · rw [strict_room yes, strict_room (valid yes)]
      exact h.grown.room
    · have none : A.strict.room m = 0 := ite_eq_right yes
      omega⟩
  kept x safe := h.kept x ⟨safe.live, safe.user, safe.high⟩
  tables := h.tables
  cached c := cached_strict.mpr (h.cached (cached_strict.mp c))

end BtcLean.Impl.ISA.GoBump
