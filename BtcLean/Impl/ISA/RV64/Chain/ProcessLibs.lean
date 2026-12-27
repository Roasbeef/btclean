import BtcLean.Impl.ISA.RV64.Chain.BestLibs
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLook
import BtcLean.Impl.ISA.RV64.Chain.OrphanLibrary
import BtcLean.Impl.ISA.RV64.Chain.StoreAnswers

/-!
  # The libraries for btcd's ProcessBlock
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go Wide

/-- The libraries that ProcessBlock uses. The BlockChain is at `b`. The methods `View` and
`Update` of its database start at `g` and `w`. -/
structure ProcessLibs (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView)
    (b g w : Word) : Prop where
  /-- The libraries for the best chain. -/
  best : BestLibs G V C b g w
  /-- The lookup of a node. -/
  look : IndexLook G V
  /-- The question whether the database has a block. -/
  store : StoreAnswers G C b g
  /-- The functions for the orphans. -/
  orphans : OrphanLibrary G O b

end BtcLean.Impl.ISA.RV64.Chain
