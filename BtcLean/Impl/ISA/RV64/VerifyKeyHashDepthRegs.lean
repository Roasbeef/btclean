import BtcLean.Impl.ISA.RV64.EvalDupRequest

/-!
  # Registers live through Core’s depth check

  Core reuses the modular inverse from the initial depth calculation
  when it counts the stack again at the end of the opcode.

  Checked claims:
  * Preservation of the loop registers and s4 composes across consecutive blocks.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Eval.Dup (LoopRegs)

variable {r : Nat → Word}

/-- In addition to the usual loop state, Core keeps the inverse
of three in s4 between the operand check and the stack limit. -/
def DepthRegs (r regs : Nat → Word) : Prop :=
  LoopRegs r regs ∧ regs 20 = r 20

/-- Two successive blocks retaining the loop registers and s4
preserve all those values across their composition. -/
theorem DepthRegs.trans {next last : Nat → Word} (a : DepthRegs r next)
    (b : DepthRegs next last) : DepthRegs r last :=
  ⟨fun j hj => (b.1 j hj).trans (a.1 j hj), b.2.trans a.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
