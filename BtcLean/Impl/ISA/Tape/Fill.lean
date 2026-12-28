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
