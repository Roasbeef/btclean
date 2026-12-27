import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.StateLibrary
import BtcLean.Impl.ISA.RV64.Chain.StepLibs

/-!
  # The libraries for btcd's loop over the periods

  The loop also needs a slice that grows and the map with the known states.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockImages
open Go

/-- What the functions of the loop rely on. -/
structure PeriodLibs (G : Program) (S : Given) (V : IndexView) (W : StateView) (t o f f' : Word) :
    Prop where
  /-- The libraries for one period. -/
  steps : StepLibs G S V t o f f'
  /-- The runtime moves a slice to a new array. -/
  msg : MessageLibrary G
  /-- The type of a pointer to a node. -/
  pointer : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType
  /-- The map with the known states. -/
  states : StateLibrary G W

end BtcLean.Impl.ISA.RV64.Chain
