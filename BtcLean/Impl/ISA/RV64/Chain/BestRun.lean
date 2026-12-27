import BtcLean.Impl.ISA.RV64.Chain.BestState
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinView

/-!
  # The state of btcd's connectBestChain between its calls

  The coins belong to the best chain that the index and the view have.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Go

/-- This is a `BestState` whose objects for the coins stand for `c`. -/
structure BestRun (G : Program) (V : IndexView) (C : CoinView) (S : Given) (A : Activation)
    (old : List (Word × Nat)) (u : Nat → Word) (i v : Word) (s : BestStore) (t : Word)
    (l : List BlockHeader) (W : Word → Word) (c : CoinState) (depth e : Nat) (q : Nat → Word)
    (m : Memory) : Prop extends BestState G V S A old u i v s t l W depth e q m where
  /-- The coins. -/
  coins : C.holds S m (u 10) s.coins c

end BtcLean.Impl.ISA.RV64.Chain
