import Lean.Elab.Deriving.ToExpr

/-!
  # Arithmetic on doubles

  The logs and the size limits of the caches use floating-point numbers. No
  consensus rule depends on one.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- An operation on two doubles. -/
inductive Real where
  | add
  | mul
  | sub
  | div
  deriving DecidableEq, Repr, Lean.ToExpr

end BtcLean.Impl.ISA.X86.Wide
