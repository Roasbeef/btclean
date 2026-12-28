import BtcLean.Impl.ISA.RV64.Tape.FunctionServes
import Lean.Elab.Command

/-!
  # The operations of a function by compiled code

  The command below runs a function with compiled code. The kernel checks the result.

  Checked claims:
  * `f.checked`: the check of the function `f` succeeds.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Reflect
open Lean Elab Command

/-- `read_function f fuel` adds the operations `f.extract` of the function `f` and the theorem
`f.checked`. -/
elab "read_function " f:ident fuel:num : command => do
  let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  let env ← getEnv
  let opts ← getOptions
  let v ← unsafe do ofExcept (env.evalConst Function opts name)
  match v.run fuel.getNat with
  | .ok (t, _, outs) => liftCoreM do
    let extract := name.str "extract"
    addDecl <| .defnDecl {
      name := extract, levelParams := [], type := mkConst ``Extract
      value := toExpr (⟨t.ops, outs⟩ : Extract), hints := .abbrev, safety := .safe }
    addDocStringCore extract s!"The operations and the results of `{name}`."
    setIrreducibleAttribute extract
    addDocStringCore extract s!"The operations of `{name}`."
    addDecl <| .thmDecl {
      name := name.str "checked", levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
        (mkApp3 (mkConst ``Function.check) (mkConst name) (mkNatLit fuel.getNat)
          (mkConst extract)) (mkConst ``Bool.true)
      value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  | .fail n => throwError "the run fails: {n}"
  | .miss _ => throwError "the run needs more words"

end BtcLean.Impl.ISA.RV64.Tape
