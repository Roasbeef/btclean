import BtcLean.Impl.ISA.BlockRules.CoinRules
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinView

/-!
  # The coins behind a call

  A function that works on the coins may replace the storage of its caller. The new
  storage consists of new objects and of parts of the old storage.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The state of the consensus model behind these blocks. -/
abbrev CoinView.after (C : CoinView) (l : List BtcLean.Block) : Consensus.ChainState :=
  BlockRules.stateAfter C.params l

/-- The run from `m` to `heap` has kept the coins of the BlockChain at `b` in the storage
`cs` or in new objects. They stand for `c` now, with a count of at most `n`. -/
def Coins (G : Program) (C : CoinView) (S : Given) (b : Word) (cs : List (Word × Nat)) (n : Nat)
    (m heap : Memory) (c : CoinState) : Prop :=
  ∃ cs' k, k ≤ n ∧ (∀ s ∈ cs', Fresh G m heap cs s) ∧ C.holds S heap b cs' { c with count := k }

end BtcLean.Impl.ISA.RV64.Go
