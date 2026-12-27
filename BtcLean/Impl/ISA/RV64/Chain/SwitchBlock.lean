import BtcLean.Impl.ISA.RV64.Chain.BlockPasses
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Coins

/-!
  # The blocks of a reorganization

  btcd has checked the header and the body of each block before it goes into the database.
  Only the checks that need the coins are left.

  Checked claims:
  * `after_length`: the number of headers of a chain.
  * `switchCount_take`, `switchCount_le`: a bound for the loaded blocks and coins.
  * `take_reverse`: one more block on top of a chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockRules
open Go

/-- The block `B` comes behind the blocks `l`. Its node is at `v`, and the database has the
block. -/
structure SwitchBlock (G : Program) (C : CoinView) (S : Given)
    (stored : Hash256 → Option BtcLean.Block) (v : Word) (B : BtcLean.Block)
    (l : List BtcLean.Block) : Prop where
  /-- The node. -/
  node : ChainAt G S v (B.header :: (C.after l).headers)
  /-- The block has passed all checks that do not need the coins. -/
  passes : BlockPasses C.pow C.params (C.after l) B
  /-- The database has it. -/
  stored : stored B.header.hash = some B

/-- The nodes `vs` are those of the blocks `xs`, which come behind the blocks `F`. The last
block of the chain comes first. -/
def Downward (G : Program) (C : CoinView) (S : Given) (stored : Hash256 → Option BtcLean.Block)
    (vs : List Word) (xs F : List BtcLean.Block) : Prop :=
  vs.length = xs.length ∧ ∀ (j : Nat) (v : Word) (B : BtcLean.Block), vs[j]? = some v →
    xs[j]? = some B → SwitchBlock G C S stored v B (xs.drop (j + 1) ++ F)

/-- The nodes `vs` are those of the blocks `xs`, which come behind the blocks `F`. The first
block behind the fork comes first. -/
def Upward (G : Program) (C : CoinView) (S : Given) (stored : Hash256 → Option BtcLean.Block)
    (vs : List Word) (xs F : List BtcLean.Block) : Prop :=
  vs.length = xs.length ∧ ∀ (j : Nat) (v : Word) (B : BtcLean.Block), vs[j]? = some v →
    xs[j]? = some B → SwitchBlock G C S stored v B ((xs.take j).reverse ++ F)

/-- The number of headers of a chain. The genesis block has one, too. -/
theorem after_length (C : CoinView) (l : List BtcLean.Block) :
    (C.after l).headers.length = l.length + 1 := height_stateAfter l

/-- This bounds the number of blocks and coins that the function loads for the blocks `xs`. -/
def switchCount (xs : List BtcLean.Block) : Nat := (xs.map fun B => 5 * B.size).sum

/-- One more block. -/
theorem switchCount_take {xs : List BtcLean.Block} {k : Nat} {B : BtcLean.Block}
    (at_ : xs[k]? = some B) :
    switchCount (xs.take (k + 1)) = switchCount (xs.take k) + 5 * B.size := by
  rw [List.take_add_one, at_, Option.toList_some, switchCount, List.map_append, List.sum_append]
  rfl

/-- The first blocks need no more than all of them. -/
theorem switchCount_le {xs : List BtcLean.Block} {k : Nat} :
    switchCount (xs.take k) ≤ switchCount xs := by
  conv_rhs => rw [← List.take_append_drop k xs, switchCount, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- The chain with one more block. -/
theorem take_reverse {xs F : List BtcLean.Block} {k : Nat} {B : BtcLean.Block}
    (at_ : xs[k]? = some B) :
    (xs.take (k + 1)).reverse ++ F = B :: ((xs.take k).reverse ++ F) := by
  rw [List.take_add_one, at_, Option.toList_some, List.reverse_append]
  rfl

end BtcLean.Impl.ISA.RV64.Chain
