import BtcLean.Impl.ISA.Tape.Operand
import BtcLean.Impl.ISA.Tape.Terms

/-!
  # Equations between the results and the inputs of a run

  Checked claims:
  * A polynomial of the inputs has its value in every list that continues them.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A linear combination of words is a polynomial of the inputs, up to multiples of a number. -/
structure Equation where
  /-- The coefficients and the words. -/
  parts : List (Int × Operand)
  /-- The polynomial. Unknown `i + 1` is input `i`. -/
  target : Terms
  /-- The number. -/
  modulus : Nat
  deriving Repr, Inhabited

/-- The value of an operand as a natural number. -/
def Operand.nat (words : List Word) (a : Operand) : Nat := ((a.value words).getD 0).toNat

/-- The value of a linear combination. -/
def total (words : List Word) : List (Int × Operand) → Int
  | [] => 0
  | (c, a) :: rest => c * a.nat words + total words rest

namespace Terms

/-- An input or the constant 1. -/
def factor (inputs : List Int) : Nat → Int
  | 0 => 1
  | i + 1 => inputs.getD i 0

/-- The value of a polynomial of the inputs. -/
def eval (inputs : List Int) : Terms → Int
  | [] => 0
  | (k, c) :: rest =>
    c * (factor inputs (k % width) * factor inputs (k / width)) + eval inputs rest

/-- The polynomial uses the first inputs alone. -/
def closed (n : Nat) (p : Terms) : Bool :=
  p.all fun t => Nat.ble (t.1 % width) n && Nat.ble (t.1 / width) n

variable {ρ : Nat → Option Int} {inputs : List Int} {p : Terms} {k : Nat}

private theorem factor_unknown (agree : ∀ i, i < inputs.length → ρ i = some (inputs.getD i 0))
    (small : k ≤ inputs.length) : unknown ρ k = some (factor inputs k) := by
  cases k with
  | zero => rfl
  | succ k => exact agree k small

/-- A polynomial of the inputs has its value. -/
theorem value_eval (agree : ∀ i, i < inputs.length → ρ i = some (inputs.getD i 0))
    (h : p.closed inputs.length = true) : p.value ρ = some (p.eval inputs) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    unfold closed at h
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    refine value_cons.mpr ⟨_, _, ?_, ih h.2, rfl⟩
    rw [monomial, factor_unknown agree (Nat.ble_eq.mp h.1.1),
      factor_unknown agree (Nat.ble_eq.mp h.1.2)]

end Terms

end BtcLean.Impl.ISA.Tape
