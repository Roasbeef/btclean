import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt

/-!
  # The nodes above a fork

  btcd's getReorganizeNodes walks from the new block and from the tip down to
  their last common ancestor. One list has the nodes in the order of their
  heights, and the other one has them in the reverse order.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The first `k` nodes of the chain that ends with the node `a`, in the order of
their heights. -/
def climb (S : Given) (a : Word) (k : Nat) : List Word := (List.range k).reverse.map (back S a)

/-- One more node. -/
theorem climb_succ (S : Given) (a : Word) (k : Nat) :
    climb S a (k + 1) = back S a k :: climb S a k := by
  simp [climb, List.range_succ]

/-- The first `k` nodes of the chain that ends with the node `a`. The last block
comes first. -/
def descend (S : Given) (a : Word) (k : Nat) : List Word := (List.range k).map (back S a)

/-- One more node. -/
theorem descend_succ (S : Given) (a : Word) (k : Nat) :
    descend S a (k + 1) = descend S a k ++ [back S a k] := by
  simp [descend, List.range_succ]

/-- The nodes from `a` down to the node behind the fork `f`. There are `n`. -/
structure Above (G : Program) (S : Given) (a f : Word) (n : Nat) : Prop where
  /-- The parent of the last one is the fork. -/
  last : back S a n = f
  /-- The fork is not nil. -/
  real : f ≠ 0#64
  /-- The number fits in a word. -/
  few : n < 2 ^ 64
  /-- No node is nil. -/
  some : ∀ j < n, back S a j ≠ 0#64
  /-- No node is the fork. -/
  other : ∀ j < n, back S a j ≠ f
  /-- The links are inputs. -/
  own : ∀ j < n, Within S.I (back S a j, 8)
  /-- They can be read. -/
  shown : ∀ j < n, Shown G.p.readable 8 (back S a j, 8)

/-- The block of the node at `a` is not known to be invalid. -/
def Clean (m : Memory) (a : Word) : Prop := readLE m (a + 112#64) 1 &&& 12#64 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
