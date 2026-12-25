import BtcLean.Impl.ISA.RV64.NumberPop
import BtcLean.Impl.ISA.RV64.PushNumber

/-!
  # The code that a numeric opcode calls on RV64

  Checked claim: the record names the code and the services of the two calls,
  PopInt and PushInt.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.ISA.Handler

/-- What a numeric opcode needs besides its own code. -/
structure NumberNeeds (G : Ground) (lib : Library) : Prop where
  /-- The pops. -/
  pop : PopCode G lib
  /-- The push. -/
  push : PushCode G lib

end BtcLean.Impl.ISA.RV64
