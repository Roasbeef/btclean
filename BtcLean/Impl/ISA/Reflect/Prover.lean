import Lean.Meta.Basic

/-!
  # The constants of a checker

  The generator of checked runs works for every machine. This record names the
  types and theorems of one of them.
-/

namespace BtcLean.Impl.ISA.Reflect

/-- The names that occur in the generated theorems. -/
structure Prover where
  /-- The type of the recorded states. -/
  state : Lean.Name
  /-- The type of the fixed data of a run. -/
  setting : Lean.Name
  /-- The statement of a stretch. Its arguments are the setting and two states. -/
  leads : Lean.Name
  /-- The theorem that a successful check proves a stretch. -/
  checked : Lean.Name
  /-- The theorem that two stretches compose. -/
  joined : Lean.Name

end BtcLean.Impl.ISA.Reflect
