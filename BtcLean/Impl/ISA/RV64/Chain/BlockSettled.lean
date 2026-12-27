import BtcLean.Impl.ISA.RV64.Chain.ChainChoice
import BtcLean.Impl.ISA.RV64.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.RV64.Chain.Marked
import BtcLean.Impl.ISA.RV64.Chain.BestStore

/-!
  # The best chain behind a new block

  This is the result of the last part of btcd's maybeAcceptBlock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The block with the node `a` is the last one of the chain `bs`. The state `c` of the coins and
the status `W` have changed to `c'` and `W'`. The best chain is the first choice, and the new
block is not an exception. -/
structure BlockSettled (G : Program) (C : CoinView) (S : Given) (a g : Word) (s s' : BestStore)
    (t : Word) (W W' : Word → Word) (c c' : CoinState) (bs : List BtcLean.Block) (q : Nat → Word) :
    Prop where
  /-- The best chain is the first choice. -/
  choice : ChainChoice G C S s.status c.stored g W' 0#64 t c'.chain
  /-- The nodes are the same. -/
  status : s'.status = s.status
  /-- The database has the same blocks. -/
  stored : c'.stored = c.stored
  /-- The loaded blocks stay. -/
  blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n
  /-- The coin cache fits to the best chain. -/
  settled : c'.ahead = none
  /-- The function returns an error only if it refuses a block of the new chain. -/
  answer : q 11 = 0#64 ∨ q 11 = ruleErrorTable ∧ Refuted C bs
  /-- The best chain stays the same, or the new block is its last one. -/
  chain : c'.chain = c.chain ∨ c'.chain = bs
  /-- Only nodes of the new chain have a new status. -/
  marked : Marked S a bs.length W W'

end BtcLean.Impl.ISA.RV64.Chain
