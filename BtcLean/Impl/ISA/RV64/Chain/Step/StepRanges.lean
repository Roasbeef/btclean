import BtcLean.Impl.ISA.RV64.Chain.Step.NodeRun
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPlace
import BtcLean.Impl.ISA.RV64.Chain.Step.VerdictAt

/-!
  # The ranges of a step of Core's chain activation on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The stack of `ActivateBestChainStep` and its callees. -/
abbrev stepWhole (r : Nat → Word) : Word × Nat := (r 2 - 1049008#64, 1049008)

/-- The stack of the callees. -/
abbrev stepStack (r : Nat → Word) : Word × Nat := (r 2 - 1049008#64, 1048576)

/-- The variables in the frame. -/
abbrev slotPart (r : Nat → Word) : Word × Nat := (r 2 - 432#64, 128)

/-- The pool for the transactions of disconnected blocks. -/
abbrev poolPart (r : Nat → Word) : Word × Nat := (r 2 - 304#64, 112)

/-- The temporary texts, the guard and the saved registers. -/
abbrev highPart (r : Nat → Word) : Word × Nat := (r 2 - 192#64, 192)

/-- The ranges that a step may change: the stack, the flag for a failed block, the verdict and the
node. -/
abbrev stepRanges (r : Nat → Word) (K : ChainPlace) (A : StepPlace) (V : ChainView)
    (R ts : List (Word × Nat)) : List (Word × Nat) :=
  stepWhole r :: (r 14, 1) :: (verdictParts A.verdict ts ++ nodeParts K V R)

/-- The ranges that the program itself uses. The blocks `new` are on the heap. The pair of
pointers to the block of the caller is only read. -/
abbrev stepOwn (r : Nat → Word) (new : List (Word × Nat)) : List (Word × Nat) :=
  new ++ [slotPart r, highPart r, (r 13, 16), (r 14, 1)]

end BtcLean.Impl.ISA.RV64.Chain
