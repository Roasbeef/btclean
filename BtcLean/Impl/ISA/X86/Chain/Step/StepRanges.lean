import BtcLean.Impl.ISA.RV64.Chain.Step.NodeRun
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPlace
import BtcLean.Impl.ISA.RV64.Chain.Step.VerdictAt

/-!
  # The ranges of a step of Core's chain activation on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain

/-- The stack of `ActivateBestChainStep` and its callees, with the return address. -/
abbrev stepWhole (r : Nat → Word) : Word × Nat := (r 4 - 1048968#64, 1048976)

/-- The stack of the callees, with their return addresses. -/
abbrev stepStack (r : Nat → Word) : Word × Nat := (r 4 - 1048968#64, 1048576)

/-- The variables in the frame. -/
abbrev slotPart (r : Nat → Word) : Word × Nat := (r 4 - 392#64, 144)

/-- The pool for the transactions of disconnected blocks. -/
abbrev poolPart (r : Nat → Word) : Word × Nat := (r 4 - 248#64, 112)

/-- The temporary texts, the guard, the saved registers and the return address. -/
abbrev highPart (r : Nat → Word) : Word × Nat := (r 4 - 136#64, 144)

/-- The guard, the saved registers and the return address. -/
abbrev savedPart (r : Nat → Word) : Word × Nat := (r 4 - 64#64, 72)

/-- The place of the empty strings. -/
abbrev tempPart (r : Nat → Word) : Word × Nat := (r 4 - 136#64, 72)

/-- The ranges that a step may change: the stack, the flag for a failed block, the verdict and the
node. -/
abbrev stepRanges (r : Nat → Word) (K : ChainPlace) (A : StepPlace) (V : ChainView)
    (R ts : List (Word × Nat)) : List (Word × Nat) :=
  stepWhole r :: (r 8, 1) :: (verdictParts A.verdict ts ++ nodeParts K V R)

/-- The ranges that the program itself uses. The blocks `new` are on the heap. The pair of
pointers to the block of the caller is only read. -/
abbrev stepOwn (r : Nat → Word) (new : List (Word × Nat)) : List (Word × Nat) :=
  new ++ [slotPart r, highPart r, (r 1, 16), (r 8, 1)]

end BtcLean.Impl.ISA.X86.Chain
