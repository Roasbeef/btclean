import BtcLean.Impl.ISA.X86.Chain.Go.QuietMove
import BtcLean.Impl.ISA.X86.Chain.Model.Library

/-!
  # A `wbMove` that writes nothing

  The simple library serves `wbMove` with a function that does nothing, so it also meets
  the stronger contract.

  Checked claims:
  * `simple_quietMove`: the simple library meets it, as it meets the contracts of
    the runtime.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open Go Wide

variable {serve : BtcLean.Impl.Btcd.RiscV.Word → State → State}

/-- A function that does nothing writes nothing. -/
theorem quietMove (moved : serve 0x422780#64 = silent) : QuietMove (program serve) where
  move _ _ _ _ _ _ ready _ _ _ _ _ :=
    leads_back moved rfl ready .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial

/-- The simple library meets it. -/
theorem simple_quietMove : QuietMove simple := quietMove rfl

end BtcLean.Impl.ISA.X86.Chain.Model
