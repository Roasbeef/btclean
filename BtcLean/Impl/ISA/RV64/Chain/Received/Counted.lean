import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainPlace

/-!
  # The numbers that `ReceivedBlockTransactions` gives to the blocks

  For each block that it takes, Core sets the number of transactions up to the block and the
  arrival number.

  Checked claims:
  * `counted_apart`, `numbered_apart`: a block that is not taken keeps its numbers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The number of transactions up to the block `e`: its own number `own e` and the number of the
block before it. -/
def countAt (own prev T : Word → Word) (e : Word) : Word :=
  own e + if prev e = 0#64 then 0#64 else T (prev e)

/-- The numbers of transactions after the blocks `es` in this order. -/
def counted (own prev : Word → Word) : (Word → Word) → List Word → Word → Word
  | T, [] => T
  | T, e :: es => counted own prev (Function.update T e (countAt own prev T e)) es

/-- The arrival numbers after the blocks `es` in this order, from the number `n` on. -/
def numbered : (Word → Int) → Nat → List Word → Word → Int
  | turn, _, [] => turn
  | turn, n, e :: es => numbered (Function.update turn e n) (n + 1) es

/-- The entries of the node with the numbers `T` and `turn`. -/
def ChainPlace.numbers (K : ChainPlace) (T : Word → Word) (turn : Word → Int) : ChainPlace :=
  { K with tree := { K.tree with txs := T, ranks := { K.tree.ranks with turn := turn } } }

variable {own prev T : Word → Word} {turn : Word → Int} {es : List Word} {x : Word} {n : Nat}

/-- A block that is not taken keeps its number of transactions. -/
theorem counted_apart (out : x ∉ es) : counted own prev T es x = T x := by
  induction es generalizing T with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ne, out⟩ := not_or.mp (List.mem_cons.not.mp out)
    rw [counted, ih out, Function.update_of_ne ne]

/-- A block that is not taken keeps its arrival number. -/
theorem numbered_apart (out : x ∉ es) : numbered turn n es x = turn x := by
  induction es generalizing turn n with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ne, out⟩ := not_or.mp (List.mem_cons.not.mp out)
    rw [numbered, ih out, Function.update_of_ne ne]

end BtcLean.Impl.ISA.RV64.Chain
