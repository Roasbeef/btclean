import BtcLean.Impl.ISA.RV64.EngineWitnessPositive
import BtcLean.Impl.ISA.Spend.PositiveExample

/-!
  # A concrete btcd RV64 return agreeing with scriptCheck

  PositiveExample supplies the ordered coins and transaction used
  by the existing agreement statement. This fixture binds the
  observed input count, selected index and two script slices for
  that input. The check is for the selected spend only.

  Checked claims:
  * With three inputs and index zero, the public constructor and
    Execute return the independently computed true verdict.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.ISA.Spend

/-- The concrete linked RV64 run on an empty scriptSig and OP_1
agrees with scriptCheck for the first input of the shared example. -/
theorem agrees :
    Execute.PositiveRun permissions live respond memory regs old entry.script entry.cap 0x5000
      (Script.scriptCheck PositiveExample.flags PositiveExample.coins PositiveExample.index
        PositiveExample.tx) := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, room, runtime, away, free,
    first, second, size, support, alloc, src, even, images, code, dispatch, push, elem,
    deeper, table, drop, checks, link, calls⟩ := positiveEntry
  exact Execute.returns_positive (n := 1) PositiveExample.flags PositiveExample.ordered
    PositiveExample.selected PositiveExample.spent PositiveExample.sig PositiveExample.pk
    (by decide) (by decide) (by decide) PositiveExample.allowed env entry clean pushOnly
    minimal witness stack room runtime away free first second size support alloc src even
    images code dispatch push elem deeper table drop checks 0x5000 link calls

end BtcLean.Impl.ISA.RV64.EngineWitness
