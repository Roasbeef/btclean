import BtcLean.Script.SigOps.Transaction

/-!
# Sums over the first inputs of a transaction

The loops over the inputs of a transaction add one term for each input. The sum
after the last input is the sum of the Lean rule.

Checked claims:

* `sumFirst_all`: the sum over all inputs is `Tx.sumOverInputs`.
* `sumFirst_next`: one more input adds its term.
* `sumFirst_room`: the sum over the first inputs and the next term are at most the
  sum over all inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

variable {f : List UInt8 → Coin → List (List UInt8) → Nat} {tx : Tx} {coins : List Coin}
  {coin : Coin} {i j : Nat}

/-- The sum over the first `i` inputs. -/
def sumFirst (f : List UInt8 → Coin → List (List UInt8) → Nat) (coins : List Coin) (tx : Tx)
    (i : Nat) : Nat :=
  ((List.range i).map fun i =>
    match tx.body.inputs.val[i]?, coins[i]? with
    | some input, some coin => f input.scriptSig.code.val coin (tx.inputWitness i)
    | _, _ => 0).sum

/-- The sum over all inputs. -/
theorem sumFirst_all : sumFirst f coins tx tx.body.inputs.val.length = tx.sumOverInputs f coins :=
  rfl

/-- One more input. -/
theorem sumFirst_next (lt : i < tx.body.inputs.val.length) (at_ : coins[i]? = some coin) :
    sumFirst f coins tx (i + 1) = sumFirst f coins tx i +
      f tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) := by
  unfold sumFirst
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    List.getElem?_eq_getElem lt, at_]

/-- The sum grows with the number of inputs. -/
theorem sumFirst_mono (le : i ≤ j) : sumFirst f coins tx i ≤ sumFirst f coins tx j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    refine ih.trans ?_
    unfold sumFirst
    rw [List.range_succ, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _

/-- The first inputs and one more are a part of all inputs. -/
theorem sumFirst_room (lt : i < tx.body.inputs.val.length) (at_ : coins[i]? = some coin) :
    sumFirst f coins tx i + f tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) ≤
      tx.sumOverInputs f coins := by
  rw [← sumFirst_next lt at_, ← sumFirst_all]
  exact sumFirst_mono lt

end BtcLean.Impl.ISA.RV64.Chain
