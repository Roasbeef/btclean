import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # Calls that keep the cached ids

  `go_call` forgets the state `Boxes` of the cached ids, because it does not
  know that a function leaves them alone. The tactic of this file calls a
  function with the theorem `leads_boxes`.

  * `go_boxes h with q heap out` is `go_call h with q heap out` for a function
    that has a hypothesis `Boxes`. It replaces this hypothesis, too.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Symbolic
open Wide

private def nowName : Name := `now
private def boxesName : Name := `boxes
private def wasName : Name := `was
private def stillName : Name := `still
private def sparesName : Name := `spares

/-- Call a function with the given theorem and keep the state of the cached
ids. The names are those of the new registers, the new memory and the result.
Conditions of the theorem that are not settled come first. -/
elab "go_boxes " spec:term " with " q:ident heap:ident pat:rcasesPat : tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let some kept ← lastFact ``Boxes | throwError "no hypothesis `Boxes`"
  let others := (← getGoals).tail
  let now := mkIdent decl.userName
  let old := mkIdent kept.userName
  let rest ← applyWith (← getMainGoal) ``leads_boxes
    [(`now, decl.toExpr), (`boxes, kept.toExpr)] []
  let some call := rest.find? `call | throwError "no call"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [call]
  evalTactic (← `(tactic| apply $spec))
  let conditions ← getGoals
  let open_ ← settleCall now
    (conditions ++ [`stores, `inside, `top, `thread, `sub, `use, `cheap].filterMap rest.find?)
  setGoals [next]
  clearNamed [stillName]
  let id := mkIdent
  evalTactic (← `(tactic|
    (clear $now $old
     intro $q $heap top thread $(id wasName) $(id nowName) $(id stillName) $(id sparesName) out
       frozen
     obtain ⟨$(id boxesName), out⟩ := out
     replace out := And.intro out True.intro
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id sparesName):ident out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     obtain ⟨$pat, -⟩ := out
     go_new)))
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.RV64.Go
