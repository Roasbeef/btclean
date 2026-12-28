import BtcLean.Impl.ISA.Tape.Num
import BtcLean.Impl.ISA.Tape.Unknown

/-!
  # Unknowns of the polynomials

  An unknown is an input of the run, a word about which the polynomials know nothing else, or the
  integer part of a quotient with a power of two.
-/

namespace BtcLean.Impl.ISA.Tape

namespace Atom

/-- The entry describes the value of its unknown. -/
structure Holds (ρ : Nat → Option Int) (a : Atom) (x : Int) : Prop where
  /-- The unknown has this value. -/
  value : ρ a.number = some x
  /-- The lower bound. -/
  low : a.low ≤ x
  /-- The upper bound. -/
  high : x ≤ a.high
  /-- The definition. -/
  quotient : a.terms ≠ [] → ∃ v, a.terms.value ρ = some v ∧ v / 2 ^ a.shift = x

variable {ρ σ : Nat → Option Int} {a : Atom} {x : Int}

/-- More unknowns do not matter. -/
theorem Holds.mono (h : a.Holds ρ x) (more : ∀ i x, ρ i = some x → σ i = some x) :
    a.Holds σ x :=
  ⟨more _ _ h.value, h.low, h.high, fun ne =>
    let ⟨v, eq, div⟩ := h.quotient ne
    ⟨v, Terms.value_mono more eq, div⟩⟩

end Atom

end BtcLean.Impl.ISA.Tape
