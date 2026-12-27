import BtcLean.Impl.ISA.Tape.Trace

/-!
  # Numbers with several limbs

  Checked claims:
  * A linear form with the weights of the limbs has the value of the number.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The number with these limbs. The first limb is the lowest one. A limb has `b` bits, but it can
be larger. -/
def limbs (b : Nat) : List Word → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ b * limbs b xs

/-- Some words with the weights of limbs. -/
def weigh (b : Nat) (c : Int) : List Operand → List (Int × Operand)
  | [] => []
  | a :: rest => (c, a) :: weigh b (c * 2 ^ b) rest

/-- The inputs from number `k` on with the weights of limbs. -/
def line (b : Nat) (c : Int) (k : Nat) : Nat → Terms
  | 0 => []
  | n + 1 => (k + 1, c) :: line b (c * 2 ^ b) (k + 1) n

variable {b k n : Nat} {c : Int} {w : Nat → Word} {l : List Operand} {xs args : List Word}

/-- The weighted sum of some words. -/
theorem sumOf_weigh : sumOf w (weigh b c l) = c * limbs b (l.map (·.of w)) := by
  induction l generalizing c with
  | nil => exact (mul_zero c).symm
  | cons a l ih =>
    rw [weigh, sumOf, ih, List.map_cons, limbs]
    push_cast
    ring

/-- The number in the inputs. -/
theorem eval_line (small : k + xs.length < Terms.width)
    (h : ∀ i x, xs[i]? = some x → args[k + i]? = some x) :
    (line b c k xs.length).eval (args.map fun x => (x.toNat : Int)) = c * limbs b xs := by
  induction xs generalizing c k with
  | nil => exact (mul_zero c).symm
  | cons x xs ih =>
    rw [List.length_cons] at small ⊢
    have one : (args.map fun x => (x.toNat : Int)).getD k 0 = x.toNat := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, show args[k]? = _ from h 0 x rfl]
      rfl
    rw [line, Terms.eval, ih (by omega) fun i y found => by
      rw [show k + 1 + i = k + (i + 1) by omega]
      exact h (i + 1) y found, limbs, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    change c * ((args.map fun x => (x.toNat : Int)).getD k 0 * 1) + _ = _
    rw [one]
    push_cast
    ring

/-- The value of a longer form. -/
theorem eval_append {inputs : List Int} {p q : Terms} :
    Terms.eval inputs (p ++ q) = p.eval inputs + q.eval inputs := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons t p ih => rw [List.cons_append, Terms.eval, Terms.eval, ih, add_assoc]

/-- The value of a product. -/
theorem eval_times {inputs : List Int} {p q : Terms} (one : p.closed inputs.length = true)
    (two : q.closed inputs.length = true) (both : (p.times q).closed inputs.length = true)
    (left : p.linear = true) (right : q.linear = true) :
    (p.times q).eval inputs = p.eval inputs * q.eval inputs := by
  have agree (i : Nat) (lt : i < inputs.length) : inputs[i]? = some (inputs.getD i 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    rfl
  exact Option.some.inj ((Terms.value_eval agree both).symm.trans
    (Terms.value_times (Terms.value_eval agree one) (Terms.value_eval agree two) left right))

end BtcLean.Impl.ISA.Tape
