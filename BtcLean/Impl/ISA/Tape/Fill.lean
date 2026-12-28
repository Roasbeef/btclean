import BtcLean.Impl.ISA.Tape.Storage

/-!
  # Many stores at once

  Checked claims:
  * If each new slot describes the new memory and all other bytes are the same, the result
    describes the new memory.
-/

namespace BtcLean.Impl.ISA.Tape.Slots

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Reflect (nth update nth_update Shape Place)

/-- Replace some slots. -/
def setAll : List (Place × Slot) → Slots → Slots
  | [], slots => slots
  | (q, s) :: rest, slots => setAll rest (slots.set q s)

variable {W : World} {t : Log} {shapes : List Shape} {m : Memory} {slots : Slots}

/-- Forget `n` slots of a list from slot `k`. Slots after the end of the list are not known. -/
def blank : Nat → Nat → List Slot → List Slot
  | _, _, [] => []
  | 0, 0, l => l
  | 0, n + 1, _ :: rest => .unknown :: blank 0 n rest
  | k + 1, n, s :: rest => s :: blank k n rest

/-- Forget `n` slots of a range from slot `k`. -/
def forget (slots : Slots) (range k n : Nat) : Slots :=
  update (blank k n (nth [] range slots)) range slots

private theorem nth_nil (j : Nat) : nth Slot.unknown j [] = .unknown := by cases j <;> rfl

private theorem nth_blank : ∀ (k n : Nat) (l : List Slot) (j : Nat),
    nth .unknown j (blank k n l) =
      if k ≤ j ∧ j < k + n then .unknown else nth .unknown j l
  | k, n, [], j => by
    have : blank k n [] = [] := by cases k <;> cases n <;> rfl
    rw [this, nth_nil, ite_self]
  | 0, 0, _ :: _, j => (ite_eq_right (by omega)).symm
  | 0, n + 1, _ :: rest, j => by
    cases j with
    | zero => exact (ite_eq_left (by omega)).symm
    | succ j =>
      change nth .unknown j (blank 0 n rest) = if _ then _ else nth .unknown j rest
      rw [nth_blank 0 n rest j]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  | k + 1, n, _ :: rest, j => by
    cases j with
    | zero => exact (ite_eq_right (by omega)).symm
    | succ j =>
      change nth .unknown j (blank k n rest) = if _ then _ else nth .unknown j rest
      rw [nth_blank k n rest j]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

private theorem nth_replace {α : Type} (d a : α) : ∀ (i j : Nat) (l : List α), nth d j l = d →
    a = d ∨ j < l.length → nth d i (update a j l) = if j = i then a else nth d i l
  | i, j, [], _, fit => by
    have empty : nth d i [] = d := by cases i <;> rfl
    have : update a j [] = [] := by cases j <;> rfl
    rcases fit with rfl | fit
    · rw [this, empty, ite_self]
    · exact absurd fit (Nat.not_lt_zero _)
  | 0, 0, _ :: _, _, _ => rfl
  | 0, _ + 1, _ :: _, _, _ => (ite_eq_right (by omega)).symm
  | _ + 1, 0, _ :: _, _, _ => (ite_eq_right (by omega)).symm
  | i + 1, j + 1, _ :: rest, one, fit => by
    change nth d i (update a j rest) = if _ then _ else nth d i rest
    rw [nth_replace d a i j rest one (fit.imp_right Nat.lt_of_succ_lt_succ)]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

/-- A forgotten slot is not known. The other slots stay. -/
theorem nth_forget (slots : Slots) (range k n i j : Nat) :
    nth .unknown j (nth [] i (slots.forget range k n)) =
      if range = i ∧ k ≤ j ∧ j < k + n then .unknown else nth .unknown j (nth [] i slots) := by
  have inside : ∀ (l : Slots), range < l.length ∨ nth [] range l = [] := by
    intro l
    induction l generalizing range with
    | nil => exact .inr (by cases range <;> rfl)
    | cons a rest ih =>
      cases range with
      | zero => exact .inl (Nat.zero_lt_succ _)
      | succ range => exact (ih range).imp_left Nat.succ_lt_succ
  have other : nth [] i (slots.forget range k n) =
      if range = i then blank k n (nth [] range slots) else nth [] i slots := by
    rcases inside slots with lt | empty
    · unfold forget
      clear inside
      induction slots generalizing range i with
      | nil => exact absurd lt (Nat.not_lt_zero _)
      | cons a rest ih =>
        cases range with
        | zero =>
          cases i with
          | zero => rfl
          | succ i => exact (ite_eq_right (by omega)).symm
        | succ range =>
          cases i with
          | zero => exact (ite_eq_right (by omega)).symm
          | succ i =>
            change nth [] i (update (blank k n (nth [] range rest)) range rest) =
              if _ then _ else nth [] i rest
            rw [ih range i (Nat.lt_of_succ_lt_succ lt)]
            exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    · have nil : blank k n [] = [] := by cases k <;> cases n <;> rfl
      unfold forget
      rw [empty, nil, nth_replace [] [] i range slots empty (.inl rfl)]
  rw [other]
  by_cases here : range = i
  · subst here
    rw [ite_eq_left rfl, nth_blank]
    exact ite_congr (propext (by simp)) (fun _ => rfl) fun _ => rfl
  · rw [ite_eq_right here, ite_eq_right fun h => here h.1]

/-- The eight bytes of a slot. -/
abbrev bytes (W : World) (m : Memory) (s : Shape) (j : Nat) : Word :=
  readLE (s.view W.place m) (BitVec.ofNat 64 (8 * j)) 8

private theorem nth_set {α : Type} (d a : α) : ∀ (i j : Nat) (l : List α),
    nth d i (update a j l) = nth d i l ∧ (i ≠ j ∨ nth d i l = d) ∨
      i = j ∧ nth d i (update a j l) = a
  | i, j, [] => by cases i <;> cases j <;> exact .inl ⟨rfl, .inr rfl⟩
  | 0, 0, _ :: _ => .inr ⟨rfl, rfl⟩
  | 0, _ + 1, _ :: _ => .inl ⟨rfl, .inl (by omega)⟩
  | _ + 1, 0, _ :: _ => .inl ⟨rfl, .inl (by omega)⟩
  | i + 1, j + 1, _ :: rest => by
    rcases nth_set d a i j rest with ⟨eq, h⟩ | ⟨eq, h⟩
    · exact .inl ⟨eq, h.imp_left (by omega)⟩
    · exact .inr ⟨by omega, h⟩

private theorem set_nth (q : Place) (c : Slot) (i j : Nat) :
    nth .unknown j (nth [] i (slots.set q c)) = nth .unknown j (nth [] i slots) ∧
      ¬(q.range = i ∧ q.offset / 8 = j) ∨
    (q.range = i ∧ q.offset / 8 = j) ∧ (nth .unknown j (nth [] i (slots.set q c)) = c ∨
      nth .unknown j (nth [] i (slots.set q c)) = .unknown) := by
  have empty (j : Nat) : nth Slot.unknown j [] = .unknown := by cases j <;> rfl
  by_cases here : q.range = i ∧ q.offset / 8 = j
  · refine .inr ⟨here, ?_⟩
    obtain ⟨rfl, rfl⟩ := here
    unfold set
    rcases nth_set [] (update c (q.offset / 8) (nth [] q.range slots)) q.range q.range slots with
      ⟨eq, ne | none⟩ | ⟨-, eq⟩
    · contradiction
    · exact .inr (by rw [eq, none, empty])
    · rw [eq]
      rcases nth_set .unknown c (q.offset / 8) (q.offset / 8) (nth [] q.range slots) with
        ⟨eq, ne | none⟩ | ⟨-, eq⟩
      · contradiction
      · exact .inr (eq.trans none)
      · exact .inl eq
  · refine .inl ⟨?_, here⟩
    unfold set
    rcases nth_set [] (update c (q.offset / 8) (nth [] q.range slots)) i q.range slots with
      ⟨eq, -⟩ | ⟨rfl, eq⟩
    · rw [eq]
    · rw [eq]
      rcases nth_set .unknown c j (q.offset / 8) (nth [] q.range slots) with ⟨eq, -⟩ | ⟨rfl, -⟩
      · exact eq
      · exact absurd ⟨rfl, rfl⟩ here

/-- The new slots describe the new memory. -/
theorem setAll_holds : ∀ (l : List (Place × Slot)) (slots : Slots),
    (∀ i s j, shapes[i]? = some s → 8 * j < s.size →
      (∃ e ∈ l, e.1.range = i ∧ e.1.offset / 8 = j) ∨
        (nth .unknown j (nth [] i slots)).Holds W t (bytes W m s j)) →
    (∀ e ∈ l, ∀ s, shapes[e.1.range]? = some s → 8 * (e.1.offset / 8) < s.size →
      e.2.Holds W t (bytes W m s (e.1.offset / 8))) →
    (setAll l slots).Holds W t shapes m
  | [], slots, old, _ => fun i s range j lt => by
    rcases old i s j range lt with ⟨e, mem, -⟩ | h
    · contradiction
    · exact h
  | (q, c) :: rest, slots, old, new => by
    refine setAll_holds rest (slots.set q c) (fun i s j range lt => ?_)
      fun e mem => new e (.tail _ mem)
    rcases set_nth (slots := slots) q c i j with ⟨eq, ne⟩ | ⟨⟨rfl, rfl⟩, eq | eq⟩
    · rcases old i s j range lt with ⟨e, mem, here⟩ | h
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact absurd here ne
        · exact .inl ⟨e, mem, here⟩
      · exact .inr (eq ▸ h)
    · exact .inr (by
        rw [eq]
        exact new _ (.head _) s range lt)
    · exact .inr (by
        rw [eq]
        exact unknown_holds)

end BtcLean.Impl.ISA.Tape.Slots
