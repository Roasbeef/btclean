import BtcLean.Impl.ISA.Spend.LeafScriptRule

/-!
  # Tapscripts that make no number too long

  An opcode that finds a number of more than four bytes throws a C++
  exception. The machine proofs of the script loop leave such runs out, and
  this is the condition for a whole Taproot spend.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (stripAnnex)

/-- The reference run of the tapscript that the witness reveals does not stop
at a number that is too long. A witness that reveals no tapscript for the
program has no such run. -/
def TapNumbers (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (program : List UInt8) : Prop :=
  ∀ items script control, stripAnnex witness = items ++ [script, control] →
    Tapscript program control script →
    tapEval flags ctx witness script items.reverse ≠ .error .invalidNumber

end BtcLean.Impl.ISA.Spend
