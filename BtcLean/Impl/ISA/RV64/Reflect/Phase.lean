import BtcLean.Impl.ISA.RV64.Reflect.Stretch

/-!
  # Instructions for the generator of a run

  The generator follows a list of phases and records the states between them.
  Nothing in this file has to be trusted, because the kernel checks every
  recorded stretch.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.ISA.Reflect

/-- One part of a run. -/
inductive Phase where
  /-- Record a new state that depends on the last one. -/
  | goto (name : Lean.Name) (next : Snapshot → Snapshot)
  /-- Execute some instructions, prove the stretch and record the result. -/
  | run (name : Lean.Name) (count : Nat)
  /-- Compute some expressions, so that their words get names, and record them. -/
  | also (name : Lean.Name) (compute : Table → Result (List Expr))

end BtcLean.Impl.ISA.RV64.Reflect
