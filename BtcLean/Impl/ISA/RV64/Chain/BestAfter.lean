import BtcLean.Impl.ISA.RV64.Chain.BestIndex
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinView

/-!
  # What btcd's connectBestChain leaves behind

  The function may replace the storage of the best chain. The new storage has the same
  form, so the next block can start with it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Go

/-- The run from `m` to `heap` has left this state of the BlockChain at `b` behind. The
storage `s` consists of new objects and of parts of `old`. -/
structure BestAfter (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m heap : Memory)
    (old : List (Word × Nat)) (b i v : Word) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) : Prop where
  /-- The storage. -/
  fresh : ∀ r ∈ s.ranges, Fresh G m heap old r
  /-- The index and the view. -/
  index : BestIndex G V S heap i v s t l W
  /-- The coins. -/
  coins : C.holds S heap b s.coins c

end BtcLean.Impl.ISA.RV64.Chain
