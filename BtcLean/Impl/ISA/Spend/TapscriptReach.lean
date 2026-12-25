import BtcLean.Impl.ISA.Spend.TapscriptRule

/-!
  # Conditions on the tapscript of a spend

  A script path runs a tapscript only if the control block commits to it. The theorems on the
  machine code state their conditions for exactly these scripts.

  Checked claims: this file only has definitions.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (stripAnnex)

/-- Every tapscript that the program commits to has at most 10,000 bytes. -/
def TapscriptShort (witness : List (List UInt8)) (program : List UInt8) : Prop :=
  ∀ items script control, stripAnnex witness = items ++ [script, control] →
    Tapscript program control script → script.length ≤ 10000

/-- The run of a tapscript that the program commits to does not stop at a number that is too
long. -/
def TapscriptNumbers (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (program : List UInt8) : Prop :=
  ∀ items script control, stripAnnex witness = items ++ [script, control] →
    Tapscript program control script →
      tapEval flags ctx witness script items.reverse ≠ .error .invalidNumber

end BtcLean.Impl.ISA.Spend
