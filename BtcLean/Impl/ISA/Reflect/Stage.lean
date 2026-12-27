import BtcLean.Impl.ISA.Reflect.Expr

/-!
  # Instructions for the generator of a checked run

  The generator follows a list of stages and records the states between them.
  Nothing in this file has to be trusted, because the kernel checks every
  recorded stretch.
-/

namespace BtcLean.Impl.ISA.Reflect

/-- One part of a run with states of the type `σ`. -/
inductive Stage (σ : Type) where
  /-- Record a new state that depends on the last one. -/
  | goto (name : Lean.Name) (next : σ → σ)
  /-- Execute some instructions, prove the stretch and record the result. -/
  | run (name : Lean.Name) (count : Nat)
  /-- Compute some expressions, so that their words get names, and record them. -/
  | also (name : Lean.Name) (compute : Table → Result (List Expr))

end BtcLean.Impl.ISA.Reflect
