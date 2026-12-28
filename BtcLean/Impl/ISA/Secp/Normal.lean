import BtcLean.Impl.ISA.Secp.Multiply
import BtcLean.Impl.ISA.Tape.Extend
import BtcLean.Impl.ISA.Tape.Reduces

/-!
  # Checks for the functions that reduce a field element

  Checked claims:
  * The check of the number before the comparison, and an equation between bit vectors, give the
    statement about the function.
-/

namespace BtcLean.Impl.ISA.Secp

set_option exponentiation.threshold 400

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (fieldPrime)

/-- The number in five argument words. -/
theorem eval_element {a : List Word} (h : a.length = 5) :
    (line 52 1 0 5).eval (a.map fun x => (x.toNat : Int)) = element a := by
  have := eval_line (b := 52) (c := 1) (k := 0) (xs := a) (args := a) (by simp [h, Terms.width])
    fun i x at_ => by rwa [Nat.zero_add]
  rwa [h, one_mul] at this

/-- The greatest number before the comparison. -/
def loose : List Nat := [2 ^ 52 - 1, 2 ^ 52 - 1, 2 ^ 52 - 1, 2 ^ 52 - 1, 2 ^ 48 + 2 ^ 8]

variable {F : Calls} {e : Extract} {last : Nat} {near : List Operand}

private theorem loose_small {xs : List Word} (h : Within xs loose) :
    limbs 52 xs < 2 * fieldPrime :=
  Nat.lt_of_le_of_lt (limbs_le h) (by decide)

private theorem twice : 2 * fieldPrime < 2 ^ 320 := by decide

/-- A checked function that reduces an element. -/
theorem Normalizes.of_check
    (h : e.approaches [] (magnitude 32) loose 52 fieldPrime last near (line 52 1 0 5) = true)
    (five : e.outs.length = 5)
    (final : ∀ args w, Trace F e last args w → Within (near.map (·.of w)) loose →
      wide 52 (e.outs.map (·.of w)) = (bif (wide 52 (near.map (·.of w))).ult
        (BitVec.ofNat 320 fieldPrime) then wide 52 (near.map (·.of w))
        else wide 52 (near.map (·.of w)) - BitVec.ofNat 320 fieldPrime) ∧
      Within (e.outs.map (·.of w)) tight) : Normalizes (e.eval F) := by
  intro a ha
  obtain ⟨w, trace, bound, eq⟩ := Extract.approach h (F := F) (by simp) ha
    (eval_element ha.length_eq)
  obtain ⟨value, outs⟩ := final a w trace bound
  have result := trace.result
  rw [Extract.result, five] at result
  rw [row, result]
  refine ⟨outs, ?_⟩
  rw [element, wide_reduce (loose_small bound) twice
    (Nat.lt_of_le_of_lt (limbs_le outs) (by decide)) value]
  exact eq

/-- A checked function that decides if an element is zero. -/
theorem TestsZero.of_check {x : Operand}
    (h : e.approaches [] (magnitude 32) loose 52 fieldPrime last near (line 52 1 0 5) = true)
    (one : e.outs[0]? = some x)
    (final : ∀ args w, Trace F e last args w → Within (near.map (·.of w)) loose →
      x.of w = bif wide 52 (near.map (·.of w)) == 0 ||
        wide 52 (near.map (·.of w)) == BitVec.ofNat 320 fieldPrime then 1#64 else 0#64) :
    TestsZero (e.eval F) := by
  intro a ha
  obtain ⟨w, trace, bound, eq⟩ := Extract.approach h (F := F) (by simp) ha
    (eval_element ha.length_eq)
  have zero_iff := wide_zero (b := 52) (loose_small bound) twice
  rw [trace.out one, final a w trace bound]
  simp only [← show _ = element a % fieldPrime from eq, zero_iff]
  by_cases zero : wide 52 (near.map (·.of w)) = 0
  · simp only [zero, BEq.rfl, Bool.true_or, Bool.cond_true, true_or, ite_true]
    rfl
  · by_cases prime : wide 52 (near.map (·.of w)) = BitVec.ofNat 320 fieldPrime <;>
      simp [prime]

/-- A checked function that gives a small element. -/
theorem Weakens.of_check (h : e.approaches [] (magnitude 32) (magnitude 1) 52 fieldPrime last
    e.outs (line 52 1 0 5) = true) (five : e.outs.length = 5) : Weakens (e.eval F) := by
  intro a ha
  have := Extract.congruent (F := F) h (by simp) ha (eval_element ha.length_eq)
  rwa [Extract.result, five] at this

/-- More operations do not change the statement about zero. -/
theorem TestsZero.of_extend {more : List Operation} (ready : e.ready 5 = true)
    (h : TestsZero ((e.extend more).eval F)) : TestsZero (e.eval F) := by
  intro a ha
  have := h a ha
  rwa [Extract.eval_extend (by rwa [show a.length = 5 from ha.length_eq])] at this

end BtcLean.Impl.ISA.Secp
