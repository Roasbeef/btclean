import BtcLean.Chainstate.Unspendable
import BtcLean.Impl.ISA.Spend.Parse

/-!
  # The outputs that btcd does not add to its coins

  Core leaves out an output whose script starts with OP_RETURN or has more than
  10,000 bytes. btcd also leaves out an output whose script has a truncated push.
  Nobody can spend such an output, because the interpreter fails at this push.

  Checked claims:
  * `leftOut_iff`: the three reasons.
  * `leftOut_of_unspendable`: btcd leaves out every output that Core leaves out.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- btcd does not add an output with this script. -/
def leftOut (script : List UInt8) : Prop :=
  script.head? = some 0x6a ∨ 10000 < script.length ∨ ¬Spend.Parses script

instance (script : List UInt8) : Decidable (Spend.Parses script) := by
  unfold Spend.Parses
  infer_instance

instance (script : List UInt8) : Decidable (leftOut script) := by
  unfold leftOut
  infer_instance

/-- btcd leaves out what Core leaves out, and scripts that do not parse. -/
theorem leftOut_iff (script : Script) : leftOut script.code.val ↔
    script.isUnspendable = true ∨ ¬Spend.Parses script.code.val := by
  rw [Script.isUnspendable_iff, leftOut, or_assoc]

/-- btcd leaves out every output that Core leaves out. -/
theorem leftOut_of_unspendable {script : Script} (h : script.isUnspendable = true) :
    leftOut script.code.val := (leftOut_iff script).mpr (.inl h)

end BtcLean.Impl.ISA.BlockRules
