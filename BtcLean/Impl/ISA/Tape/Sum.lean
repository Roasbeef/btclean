import BtcLean.Impl.ISA.Tape.Num

/-!
  # Words as sums of earlier words

  The code tests for a carry by a comparison of a sum with one of its parts. The difference of
  these two words is the sum of the other parts, which has better bounds than the difference of
  the bounds.

  Checked claims:
  * If the search for a part succeeds, it returns bounds for the sum of the other parts.
-/

namespace BtcLean.Impl.ISA.Tape

/-- A word with its description, and the words of which it is the sum. -/
inductive Sum where
  /-- No sum. -/
  | one (index : Nat) (x : Num)
  /-- The sum of two words. -/
  | plus (index : Nat) (x : Num) (a b : Sum)
  deriving Repr, Inhabited

namespace Sum

/-- The number of the word. -/
def index : Sum → Nat
  | one i _ => i
  | plus i _ _ _ => i

/-- The description of the word. -/
def num : Sum → Num
  | one _ x => x
  | plus _ x _ _ => x

/-- The descriptions fit, and the sums are sums. -/
def Is (ρ : Nat → Option Int) : Sum → Int → Prop
  | one _ x, v => x.Is ρ v
  | plus _ x a b, v => x.Is ρ v ∧ ∃ y z, Is ρ a y ∧ Is ρ b z ∧ v = y + z

variable {ρ σ : Nat → Option Int} {t : Sum} {v w : Int} {p : Terms} {j n : Nat}

/-- The description of the whole word. -/
theorem Is.num (h : t.Is ρ v) : t.num.Is ρ v := by
  cases t with
  | one i x => exact h
  | plus i x a b => exact h.1

/-- More unknowns do not matter. -/
theorem Is.mono (h : t.Is ρ v) (more : ∀ i x, ρ i = some x → σ i = some x) : t.Is σ v := by
  induction t generalizing v with
  | one i x => exact Num.Is.mono h more
  | plus i x a b ih ih' =>
    obtain ⟨one, y, z, two, three, eq⟩ := h
    exact ⟨one.mono more, y, z, ih two, ih' three, eq⟩

/-- Search for a part, and return bounds for the sum of the others. -/
def without (j : Nat) (p : Terms) : Nat → Sum → Option (Int × Int)
  | 0, _ => none
  | fuel + 1, t => match t.index.beq j with
    | true => match t.num.terms.beq p with
      | true => some (0, 0)
      | false => none
    | false => match t with
      | one _ _ => none
      | plus _ _ a b => match without j p fuel a with
        | some (l, h) => some (l + b.num.low, h + b.num.high)
        | none => match without j p fuel b with
          | some (l, h) => some (l + a.num.low, h + a.num.high)
          | none => none

/-- The bounds hold for the difference of the word and its part. -/
theorem without_bounds {l r : Int} (h : without j p n t = some (l, r)) (ht : t.Is ρ v)
    (hp : p.value ρ = some w) : l ≤ v - w ∧ v - w ≤ r := by
  induction n generalizing t v l r with
  | zero => contradiction
  | succ n ih =>
    unfold without at h
    split at h
    · split at h
      · rename_i eq
        cases h
        have := ht.num.value
        rw [Terms.eq_of_beq eq, hp] at this
        cases this
        omega
      · contradiction
    · split at h
      · contradiction
      · rename_i a b _
        obtain ⟨-, y, z, ha, hb, rfl⟩ := ht
        split at h
        · rename_i eq
          cases h
          have := ih eq ha
          have := hb.num.low
          have := hb.num.high
          omega
        · split at h
          · rename_i eq
            cases h
            have := ih eq hb
            have := ha.num.low
            have := ha.num.high
            omega
          · contradiction

end Sum

end BtcLean.Impl.ISA.Tape
