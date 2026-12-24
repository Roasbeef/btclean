import BtcLean.Impl.ISA.Spend.DerFailure
import BtcLean.Script.Interpreter.Flags
import BtcLean.Script.Token

/-!
  # The common DER decision before parsing an empty public key

  Both btcd targets test for a nonempty signature before the strict
  encoding check. A classified failure returns before the key parser.

  Checked claims:
  * A fault requires DERSIG, a nonempty signature and that exact classifier result.
  * Otherwise every enabled check on a nonempty signature passed.
-/

namespace BtcLean.Impl.ISA.Spend

/-- The encoding check runs only for a nonempty signature with DERSIG
enabled. Its result is the original prefix classifier's result. -/
def zeroKeyFault (flags : Script.Flags) (signature : Script.Token) : Option DerFailure :=
  if flags.derSig = true ∧ signature.data ≠ [] then DerFailure.classify signature.data else none

variable {flags : Script.Flags} {signature : Script.Token} {fault : DerFailure}

/-- A selected fault is the classifier result for a nonempty input
with the original DERSIG flag set. -/
theorem zeroKeyFault_eq_some :
    zeroKeyFault flags signature = some fault ↔
      flags.derSig = true ∧ signature.data ≠ [] ∧
        DerFailure.classify signature.data = some fault := by
  unfold zeroKeyFault
  split
  · rename_i enabled
    simp [enabled.1, enabled.2]
  rename_i absent
  exact ⟨by simp, fun ⟨on, full, _⟩ => (absent ⟨on, full⟩).elim⟩

/-- No error was selected precisely when the enabled check on a
nonempty signature would yield no fault. -/
theorem zeroKeyFault_eq_none :
    zeroKeyFault flags signature = none ↔
      (flags.derSig = true → signature.data ≠ [] →
        DerFailure.classify signature.data = none) := by
  unfold zeroKeyFault
  split
  · rename_i enabled
    exact ⟨fun good _ _ => good, fun h => h enabled.1 enabled.2⟩
  rename_i absent
  exact ⟨fun _ on full => (absent ⟨on, full⟩).elim, fun _ => rfl⟩

end BtcLean.Impl.ISA.Spend
