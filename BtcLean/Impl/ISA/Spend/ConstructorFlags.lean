import BtcLean.Impl.ISA.Spend.WitnessFlags
import BtcLean.Impl.ISA.Spend.WitnessCaller
import BtcLean.Impl.ISA.Spend.TxBodyAt
import BtcLean.Impl.ISA.Spend.TxSubset

/-!
  # Consensus arguments and the stripped transaction in NewEngine

  A legacy input uses a stripped transaction for signing. When WITNESS
  is enabled, this projection supplies the selected count only if the
  selected witness is empty. With WITNESS disabled the count is unused.

  Checked claims:
  * The disabled witness branch clears all four tested masks on both targets.
  * Storing the low word and reading four bytes recovers the full argument.
  * The stripped input has a zero count at the address the helper reads.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open RV64.EngineWitness (Segment)

/-- Disabling WITNESS leaves CLEANSTACK, SIGPUSHONLY and MINIMALDATA
clear without constraining P2SH or the other consensus bits. -/
theorem btcdFlagArgument_withoutWitness (f : Script.Flags) (off : f.witness = false) :
    let w := ((btcdFlagArgument f).truncate 32).zeroExtend 64
    w &&& 32 = 0 ∧ w &&& 1024 = 0 ∧ w &&& 256 = 0 ∧ w &&& 4096 = 0 ∧
    w.getLsbD 5 = false ∧ w.getLsbD 10 = false ∧ w.getLsbD 8 = false ∧
    w.getLsbD 12 = false := by
  cases f
  decide +revert +kernel

/-- The consensus word never enables CLEANSTACK, including at the
script switch on inputs for which WITNESS is active. -/
theorem btcdFlagArgument_clean (f : Script.Flags) :
    let w := ((btcdFlagArgument f).truncate 32).zeroExtend 64
    w &&& 32 = 0 ∧ w.getLsbD 5 = false := by
  cases f
  decide +revert +kernel

/-- The four-byte engine field retains every bit of the zero-extended
constructor argument. -/
theorem btcdFlagArgument_stored (f : Script.Flags) :
    ((btcdFlagArgument f).truncate 32).zeroExtend 64 = btcdFlagArgument f := by
  simp [btcdFlagArgument]

/-- In the stripped body the selected input's witness length is zero.
Both scripts and all installed images remain available to the caller. -/
theorem TxFixture.BodyAt.witnessCaller {m : Memory} {i : Nat} {body : TxBody}
    {sig pk : List UInt8} {images : List Segment}
    (seen : TxFixture.BodyAt m 0x2000 i body)
    (ok : Segment.Installed m (SplitFixture.parts i body.inputs.val.length sig pk images)) :
    WitnessCaller m i body.inputs.val.length 0 sig pk images := by
  have empty := (seen.input i seen.valid).2.1.2.2.2.2.1
  rw [TxFixture.inputPtr, ite_eq_left rfl] at empty
  exact ⟨ok, empty⟩

end BtcLean.Impl.ISA.Spend
