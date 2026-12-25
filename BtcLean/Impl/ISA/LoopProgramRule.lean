import BtcLean.Impl.ISA.LoopWitnessRule

/-!
  # The rule for the script that leaves a witness program

  btcd's loop first runs the output script, or the redeem script of a P2SH input. If this
  script leaves the program as a true item, the loop runs the witness script.

  Checked claims:
  * This module contains only definitions.
-/

namespace BtcLean.Impl.ISA.Loop

/-- The rules of SegWit for the script of a version-zero program. -/
def segwit (ctx : Script.Context) : Script.Context := { ctx with sigVersion := .witnessV0 }

/-- The rule for a spend with a version-zero witness program after the script that leaves
the program. That script ends with the given stack. -/
def ProgramRule (ctx : Script.Context) (program : List UInt8) (witness : List (List UInt8))
    (stack : List (List UInt8)) : Prop :=
  TopTrue false stack ∧ ∃ script rest, Starts program witness script rest ∧
    Clean (evalList (segwit ctx) [script] rest)

/-- The rule after the run of the script that leaves the program. -/
def ProgramLeft (ctx : Script.Context) (program : List UInt8) (witness : List (List UInt8)) :
    Except Script.ScriptError (List (List UInt8)) → Prop
  | .ok stack => ProgramRule ctx program witness stack
  | .error _ => False

end BtcLean.Impl.ISA.Loop
