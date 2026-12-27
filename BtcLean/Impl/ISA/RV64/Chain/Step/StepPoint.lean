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

/-- The program has the pool for the transactions of disconnected blocks and `k` references to the
block of the caller. The active chain has all blocks that the program has connected. -/
def StepPoint.Open (S : StepPoint) (k : Nat) : Prop :=
  ∃ z, S.stage = ⟨k, true, z⟩ ∧ z ≤ S.view.active.length

variable {S S' : StepPoint} {k : Nat}

/-- This stays the same with the stage and the active chain. -/
theorem StepPoint.Open.calm (h : S.Open k) (stage : S'.stage = S.stage)
    (active : S'.view.active = S.view.active) : S'.Open k :=
  have ⟨z, here, le⟩ := h
  ⟨z, stage.trans here, active ▸ le⟩

end BtcLean.Impl.ISA.RV64.Chain
