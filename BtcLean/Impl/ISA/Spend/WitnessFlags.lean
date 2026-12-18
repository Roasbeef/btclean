import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.RV64.EngineWitnessSetup

/-!
  # The Go constructor receives the consensus flag word

  The two btcd targets test the same three policy bits and the
  two witness-related switches. The remaining consensus switches
  are retained in the original word.

  Checked claims:
  * Both sets of bit tests hold for the same enabled switches.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)

/-- This is the zero-extended Go argument seen by NewEngine. -/
def btcdFlagArgument (flags : Script.Flags) : Word :=
  (btcdFlagWord flags).zeroExtend 64

/-- At either constructor entry, the three tested policy
bits are clear. The two witness-related masks are set when requested. -/
theorem btcdFlagArgument_witness (f : Script.Flags) (on : f.witness = true)
    (p2sh : f.p2sh = true) :
    let w := ((btcdFlagArgument f).truncate 32).zeroExtend 64
    w &&& 32 = 0 ∧ w &&& 1024 = 0 ∧ w &&& 256 = 0 ∧
    w &&& 4096 ≠ 0 ∧ w &&& 1 ≠ 0 ∧
    w.getLsbD 5 = false ∧ w.getLsbD 10 = false ∧ w.getLsbD 8 = false ∧
    w.getLsbD 12 = true ∧ w.getLsbD 0 = true := by
  cases f
  decide +revert +kernel

end BtcLean.Impl.ISA.Spend
