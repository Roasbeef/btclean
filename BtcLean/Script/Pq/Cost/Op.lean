import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
  # Resources of an operation, and the bound prices give

  A block is limited in two quantities: its weight, and the validation
  budget that its weight buys. A repeated script fragment uses some of each
  and takes some time to run. An attacker picks how often to repeat each
  fragment, so the slowest valid block is a linear program, and any choice
  of prices for the two limits bounds it from above (weak duality). A bound
  is therefore checkable without trusting the search that found it.

  Budget is counted in units of which one weight unit buys 10,000, the
  scale of BIP440.

  Checked claims:
  * `time_le_of_prices`: if every fragment's time is covered by its weight
    and charge at given prices, so is the time of any block.
  * `charge_le_weight`: if each input's budget is its witness plus a grant
    no larger than the weight of its other bytes, the charges of a block
    never exceed its weight.
-/

namespace BtcLean.Script.Pq.Cost

/-- Budget units bought by one weight unit. -/
def unitsPerWeight : Nat := 10_000

/-- A script fragment an attacker can repeat. -/
structure Op where
  /-- What the fragment is. -/
  name : String
  /-- The weight of one repetition, with any witness bytes it must bring. -/
  weight : Nat
  /-- The budget units one repetition is charged. -/
  charge : Nat
  /-- The time one repetition takes, in picoseconds. -/
  time : Nat
  deriving Repr, DecidableEq

/-- A bound on block time from prices. If `scale * time` of every fragment
in a block is at most `y` per weight unit plus `z` per budget unit, then a
block within weight `W` and budget `C` takes at most `(y * W + z * C) /
scale`. -/
theorem time_le_of_prices {block : List Op} {scale y z W C : Nat}
    (hprice : ∀ op ∈ block, scale * op.time ≤ y * op.weight + z * op.charge)
    (hweight : (block.map Op.weight).sum ≤ W) (hcharge : (block.map Op.charge).sum ≤ C) :
    scale * (block.map Op.time).sum ≤ y * W + z * C := by
  have key : scale * (block.map Op.time).sum ≤
      y * (block.map Op.weight).sum + z * (block.map Op.charge).sum := by
    clear hweight hcharge
    induction block with
    | nil => simp
    | cons op rest ih =>
      have h₁ := hprice op (by simp)
      have h₂ := ih fun o ho => hprice o (by simp [ho])
      simp only [List.map_cons, List.sum_cons]
      linarith
  exact key.trans (Nat.add_le_add (Nat.mul_le_mul_left y hweight) (Nat.mul_le_mul_left z hcharge))

/-- A per-input budget bounds the whole block. Each entry is an input's
non-witness weight, its witness size and its total charge. If every input
is charged at most its witness plus a grant, and the grant is at most the
input's non-witness weight, the block's charges are at most its weight. An
input has at least 41 non-witness bytes, so any grant up to 164 qualifies. -/
theorem charge_le_weight {inputs : List (Nat × Nat × Nat)} {grant : Nat}
    (hbase : ∀ i ∈ inputs, grant ≤ i.1) (hbudget : ∀ i ∈ inputs, i.2.2 ≤ i.2.1 + grant) :
    (inputs.map fun i => i.2.2).sum ≤ (inputs.map fun i => i.1 + i.2.1).sum := by
  refine List.sum_le_sum fun i hi => ?_
  have := hbase i hi
  have := hbudget i hi
  omega

end BtcLean.Script.Pq.Cost
