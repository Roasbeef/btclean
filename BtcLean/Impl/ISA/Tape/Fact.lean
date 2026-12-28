import BtcLean.Impl.ISA.Tape.Num

/-!
  # Known quotients

  The analysis remembers a polynomial for the integer part of each quotient that it needed.
-/

namespace BtcLean.Impl.ISA.Tape

/-- A quotient with a power of two. -/
structure Fact where
  /-- The exponent of the divisor. -/
  shift : Nat
  /-- The dividend. -/
  terms : Terms
  /-- The integer part of the quotient. -/
  result : Terms
  deriving Repr, Inhabited

namespace Fact

/-- The quotient has the recorded value. -/
def Holds (ρ : Nat → Option Int) (f : Fact) : Prop :=
  ∃ v q, f.terms.value ρ = some v ∧ f.result.value ρ = some q ∧ v / 2 ^ f.shift = q

variable {ρ σ : Nat → Option Int} {f : Fact}

/-- More unknowns do not matter. -/
theorem Holds.mono (h : f.Holds ρ) (more : ∀ i x, ρ i = some x → σ i = some x) : f.Holds σ :=
  let ⟨v, q, one, two, div⟩ := h
  ⟨v, q, Terms.value_mono more one, Terms.value_mono more two, div⟩

/-- A key for the search. -/
def key (shift : Nat) : Terms → Nat
  | [] => shift
  | (k, c) :: rest => match c with
    | .ofNat n => (key shift rest * 1000003 + k * 8191 + n) % 0x1fffffffffffffff
    | .negSucc n => (key shift rest * 1000003 + k * 8191 + n * 31 + 7) % 0x1fffffffffffffff

end Fact

end BtcLean.Impl.ISA.Tape
