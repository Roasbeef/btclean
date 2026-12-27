import BtcLean.Impl.ISA.RV64.Chain.Go.ListAt
import BtcLean.Impl.ISA.RV64.Chain.ReorgState

/-!
  # The state of btcd's getReorganizeNodes in a loop

  Each loop changes one of the two lists. The elements of this list are new
  objects of the function. They are in one pool with the ranges that the loop
  does not change or that its callees change.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The loop changes the list at `l`. This list has the elements `xs` with the
nodes `vs`. The other ranges of the pool are `X`. -/
structure ReorgWalk (G : Program) (S : Given) (A : Activation) (u : Nat → Word)
    (i v D L f : Word) (new : List (Word × Nat)) (e : Nat) (X : List (Word × Nat)) (l : Word)
    (xs vs : List Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The state of the function. -/
  state : ReorgState G S A u i v D L f new e r m
  /-- The function owns the elements and the other ranges. -/
  pool : Pool G S A (u 2 + 18446744073709551528#64) (reorgHolds u i v D L) (X ++ elements xs) m
  /-- The list. -/
  list : ListAt m l xs vs
  /-- The elements meet no other range of the pool. -/
  far : ∀ s ∈ elements xs, Away s X
  /-- The program may write them. -/
  owned : ∀ s ∈ elements xs, Owned G.p.readable G.p.writable 8 s
  /-- They are new. -/
  fresh : ∀ s ∈ elements xs, Fresh G A.mem m [] s

end BtcLean.Impl.ISA.RV64.Chain
