import BtcLean.Impl.ISA.Core.StackUnits
import BtcLean.Script.Taproot.Annex

/-!
  # The length of the script that a Taproot witness reveals

  The storage for the run of a tapscript grows with the length of the script.
  The longest item of the witness bounds it before the script is known.

  Checked claims:
  * The script is not longer than the longest item of the whole witness, with
    or without an annex.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Core (longest le_longest)
open BtcLean.Script.Taproot (stripAnnex)

variable {witness init : List (List UInt8)} {script control : List UInt8}

/-- The script before the control block is not longer than the longest item. -/
theorem leaf_longest (shape : stripAnnex witness = init ++ [script, control]) :
    script.length ≤ longest witness := by
  refine le_longest ?_
  have mem : script ∈ stripAnnex witness := by simp [shape]
  unfold stripAnnex at mem
  split at mem
  · exact List.dropLast_subset _ mem
  · exact mem

end BtcLean.Impl.ISA.Spend
