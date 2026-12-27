import BtcLean.Impl.ISA.Tape.Operation

/-!
  # The function that a piece of code computes
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The operations of a function, the last one first, and its results. -/
structure Extract where
  /-- The operations. -/
  ops : List Operation
  /-- The results. -/
  outs : List Operand
  deriving Repr, Inhabited, Lean.ToExpr

/-- The results for some arguments. -/
def Extract.eval (F : Calls) (e : Extract) (args : List Word) (j : Nat) : Word :=
  ((e.outs[j]?).bind (·.value (words F args.reverse e.ops))).getD 0

end BtcLean.Impl.ISA.Tape
