import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.X86.EvalEncodingCall

/-!
  # The consensus argument to x86-64 CHECKSIG

  The caller passes the low 32 bits of the verification word.
  Base script version and consensus flags are distinct arguments.

  Checked claims:
  * The register preserves all seven bits and disables policy-only checks.
  * DERSIG alone determines the encoding test on nonempty signatures.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Consensus

open BtcLean.Impl.Btcd.RiscV (Word)
open Spend

/-- The x86-64 register holds the zero-extended VerifyScript word. -/
def argument (flags : Script.Flags) : Word := (coreFlagWord flags).zeroExtend 64

/-- A second 32-bit register move keeps the full original argument. -/
theorem move (flags : Script.Flags) :
    ((argument flags).truncate 32).zeroExtend 64 = argument flags := by
  simp [argument]

/-- The 32-bit STRICTENC mask test also yields zero after a register move. -/
theorem hashType (flags : Script.Flags) : argument flags &&& 2 = 0 := by
  cases flags
  decide +revert +kernel

/-- Policy masks are clear and bit two alone selects signature encoding. -/
theorem masks (flags : Script.Flags) :
    argument flags &&& 0x10000 = 0 ∧ argument flags &&& 0x4000 = 0 ∧
    argument flags &&& 0x8000 = 0 ∧ (argument flags).truncate 8 &&& 2 = 0 ∧
    (argument flags).truncate 8 &&& 8 = 0 ∧
    (argument flags).truncate 8 &&& 14 = (if flags.derSig then 4 else 0) := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.X86.Eval.Consensus
