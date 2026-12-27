import BtcLean.Impl.ISA.Reflect.Generate
import BtcLean.Impl.ISA.X86.Reflect.Stretch

/-!
  # The command for checked runs on x86-64

  `reflect_amd64 code shapes inputs start stages` adds `table`, `setting`, the
  recorded states and the proved stretches to the current namespace. `inputs`
  is the number of free words, including name 0.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open Lean Elab Command
open BtcLean.Impl.ISA.Reflect hiding Expr
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)

/-- The theorems about x86-64. -/
private def prover : Prover :=
  ⟨``Snapshot, ``Setting, ``Setting.Leads, ``Setting.leads_of_check, ``Setting.Leads.trans⟩

/-- Run the stages with compiled code, and prove the stretches in the kernel. -/
elab "reflect_amd64 " code:ident shapes:ident inputs:num start:ident stages:ident : command => do
  let resolve (i : Ident) := liftCoreM (realizeGlobalConstNoOverloadWithInfo i)
  let codeName ← resolve code
  let shapesName ← resolve shapes
  let startName ← resolve start
  let stagesName ← resolve stages
  let env ← getEnv
  let opts ← getOptions
  let eval (α : Type) (n : Name) : CommandElabM α := unsafe do
    ofExcept (env.evalConst α opts n)
  let codeV ← eval CodeNumeral codeName
  let shapesV ← eval (List Shape) shapesName
  let startV ← eval Snapshot startName
  let stagesV ← eval (List (Stage Snapshot)) stagesName
  match Generate.follow inputs.getNat Snapshot.pc (advance · shapesV codeV ·) stagesV startV with
  | .error e => throwError e
  | .ok (t, marks) =>
    Generate.emit prover
      (fun t => mkApp3 (mkConst ``Setting.mk) t (mkConst shapesName) (mkConst codeName))
      startName t marks

end BtcLean.Impl.ISA.X86.Reflect
