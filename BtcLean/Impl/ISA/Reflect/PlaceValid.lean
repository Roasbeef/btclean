import BtcLean.Impl.ISA.Reflect.Place

/-!
  # Valid places of memory accesses

  Checked claims:
  * A successful search returns a range that contains the whole access, with
    the alignment and the permission that the access needs.
-/

namespace BtcLean.Impl.ISA.Reflect.Place

/-- The place satisfies all conditions of the access. -/
structure Valid (shapes : List Shape) (base off width : Nat) (write : Bool) (q : Place)
    (s : Shape) : Prop where
  /-- The range has this number. -/
  range : shapes[q.range]? = some s
  /-- The range has the same base address. -/
  base : s.base = base
  /-- The offsets agree. -/
  offset : off = s.offset + q.offset
  /-- The access ends inside the range. -/
  bound : q.offset + width ≤ s.size
  /-- The start of the range has the alignment of the access. -/
  align : s.align % width = 0
  /-- The offset has the alignment of the access. -/
  part : q.offset % width = 0
  /-- A store needs a writable range. -/
  writable : write = true → s.writable = true

/-- A successful search returns a valid place. -/
theorem find_valid {base off width : Nat} {write : Bool} {all : List Shape} {q : Place} :
    ∀ {i : Nat} {shapes : List Shape}, (∀ j, shapes[j]? = all[i + j]?) →
      find base off width write i shapes = .ok q → ∃ s, Valid all base off width write q s
  | _, [], _, h => by contradiction
  | i, s :: rest, same, h => by
    unfold find at h
    split at h
    · rename_i inside
      split at h
      · rename_i fine
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at inside fine
        have low := Nat.ble_eq.mp inside.1.2
        have high := Nat.ble_eq.mp inside.2
        exact ⟨s, by have := same 0; simpa using this.symm, Nat.eq_of_beq_eq_true inside.1.1,
          by dsimp only; omega, by dsimp only; omega, Nat.eq_of_beq_eq_true fine.1.1,
          Nat.eq_of_beq_eq_true fine.1.2,
          fun w => fine.2.resolve_right (by rw [w]; decide)⟩
      · contradiction
    · exact find_valid (fun j => by
        have := same (j + 1)
        rwa [List.getElem?_cons_succ, show i + (j + 1) = i + 1 + j by omega] at this) h

end BtcLean.Impl.ISA.Reflect.Place
