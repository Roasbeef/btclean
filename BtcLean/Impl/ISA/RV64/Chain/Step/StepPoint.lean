import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainView
import BtcLean.Impl.ISA.RV64.Chain.Step.Stage

/-!
  # A point in the run of a step of Core's chain activation
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- What the program has reached. -/
structure StepPoint where
  /-- The stage of the node. -/
  stage : Stage
  /-- The state of the chain selection. -/
  view : ChainView
  /-- The ranges of the rest of the node. -/
  rest : List (Word × Nat)
  /-- The mode of the verdict. -/
  mode : Word
  /-- The code of the verdict. -/
  code : Word
  /-- The blocks of the texts of the verdict. -/
  texts : List (Word × Nat)
  /-- The blocks of the program. -/
  blocks : List (Word × Nat)
  /-- The room that the program has used at most. -/
  cost : Nat
  /-- The flag for a failed block. -/
  flag : Word

end BtcLean.Impl.ISA.RV64.Chain
