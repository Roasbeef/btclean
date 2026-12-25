import BtcLean.Impl.ISA.StackInput

/-!
  # The end of the last script on RV64

  After the script with index two, Step looks for a nested witness program,
  and the final check demands a clean stack from a version-zero program.

  Checked claims:
  * This module states when neither test stops the engine.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- Either there is no witness program, or it is a native program of version
zero and the main stack has no item below the top one. -/
def Closing (m : Memory) (vm : Word) (d : Nat) : Prop :=
  readLE m (vm + 392) 8 = 0 ∨
    readLE m (vm + 392) 8 ≠ 0 ∧ readLE m (vm + 384) 8 = 0 ∧ readLE m (vm + 82) 1 = 0 ∧ d = 0

variable {m heap : Memory} {vm : Word} {d : Nat}

/-- The fields decide. -/
theorem Closing.kept (h : Closing m vm d)
    (at82 : readLE heap (vm + 82) 1 = readLE m (vm + 82) 1)
    (at384 : readLE heap (vm + 384) 8 = readLE m (vm + 384) 8)
    (at392 : readLE heap (vm + 392) 8 = readLE m (vm + 392) 8) : Closing heap vm d := by
  unfold Closing
  rw [at82, at384, at392]
  exact h

end BtcLean.Impl.ISA.RV64.ScriptHash
