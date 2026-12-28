import BtcLean.Impl.ISA.RV64.Tape.FunctionServes
import Lean.Elab.Command

/-!
  # The operations of a function by compiled code

  The command below runs a function with compiled code. The kernel checks the result.

  Checked claims:
  * `f.checked`: the check of the function `f`, or of its run to an address, succeeds.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Reflect
open Lean Elab Command

/-- Add the operations `name.extract` and the theorem `name.checked`, which states that `check`
gives `true` on them. -/
private def addChecked (name : Name) (t : Log) (outs : List Operand)
    (check : Lean.Expr → Lean.Expr) :
    CommandElabM Unit := liftCoreM do
  let extract := name.str "extract"
  addDecl <| .defnDecl {
    name := extract, levelParams := [], type := mkConst ``Extract
    value := toExpr (⟨t.ops, outs⟩ : Extract), hints := .abbrev, safety := .safe }
  addDocStringCore extract s!"The operations and the results of `{name}`."
  setIrreducibleAttribute extract
  addDecl <| .thmDecl {
    name := name.str "checked", levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (check (mkConst extract))
      (mkConst ``Bool.true)
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }

/-- The function with the name `f`. -/
private def functionNamed (f : Ident) : CommandElabM (Name × Function) := do
  let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  let env ← getEnv
  let opts ← getOptions
  let v ← unsafe do ofExcept (env.evalConst Function opts name)
  return (name, v)

/-- `read_function f fuel` adds the operations `f.extract` of the function `f` and the theorem
`f.checked`. -/
elab "read_function " f:ident fuel:num : command => do
  let (name, v) ← functionNamed f
  match v.run fuel.getNat with
  | .ok (t, _, outs) =>
    let head := mkApp2 (mkConst ``Function.check) (mkConst name) (mkNatLit fuel.getNat)
    addChecked name t outs (mkApp head)
  | .fail n => throwError "the run fails: {n}"
  | .miss _ => throwError "the run needs more words"

/-- `read_segment f fuel stop gives` adds the operations `f.extract` of the run of `f` to the
address `stop`, with the registers `gives` as results, and the theorem `f.checked`. -/
elab "read_segment " f:ident fuel:num stop:num "[" gives:num,* "]" : command => do
  let (name, v) ← functionNamed f
  let registers := gives.getElems.toList.map (·.getNat)
  match v.runTo fuel.getNat stop.getNat registers with
  | .ok (t, _, outs) =>
    let head := mkApp4 (mkConst ``Function.checkTo) (mkConst name) (mkNatLit fuel.getNat)
      (mkNatLit stop.getNat) (toExpr registers)
    addChecked name t outs (mkApp head)
  | .fail n => throwError "the run fails: {n}"
  | .miss _ => throwError "the run needs more words"

end BtcLean.Impl.ISA.RV64.Tape
