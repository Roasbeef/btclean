import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.Ranges

/-!
  # What a step of RV64 EvalChecksig may change

  The saved registers, the script object and its block have to stay.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A range that may change while the helper's record stays valid. -/
structure HelperBeside (sp data : Word) (cap : Nat) (r : Word × Nat) : Prop where
  /-- The saved registers. -/
  high : Apart r (sp + 120#64, 120)
  /-- The script object. -/
  object : Apart r (sp + 56#64, 32)
  /-- The script's block. -/
  block : ∀ b ∈ scriptBlocks data cap, Apart r b

end BtcLean.Impl.ISA.RV64.CoreSpend
