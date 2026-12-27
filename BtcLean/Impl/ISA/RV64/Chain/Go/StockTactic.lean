import BtcLean.Impl.ISA.RV64.Chain.Go.StockCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # Calls that keep the caches and the answers about soft forks

  `go_call` forgets the state `Stock`, because it does not know that a function leaves the
  caches and the answers alone. The tactic of this file calls a function with the theorem
  `leads_stock`.

  * `go_stock h with q heap out` is `go_call h with q heap out` for a function that has a
    hypothesis `Stock`. It replaces this hypothesis, too. The hypothesis `gain` adds a new
    object to the ranges that the answers do not meet.
  * `go_ask state with q heap out` calls `deploymentState`. The hypothesis `state` is of the type
    `DeploymentOn`.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Symbolic
open Wide

private def nowName : Name := `now
private def stockName : Name := `stock
private def wasName : Name := `was
private def stillName : Name := `still
private def gainName : Name := `gain
private def sparesName : Name := `spares

/-- The state behind the call. -/
private def finish (now old : Ident) (next : MVarId) (q heap : Ident)
    (pat : TSyntax `rcasesPat) (gain : Bool) : TacticM Unit := do
  setGoals [next]
  clearNamed [stillName, gainName]
  let id := mkIdent
  let first ← if gain then `(tactic| obtain ⟨$(id stockName), $(id gainName), out⟩ := out)
    else `(tactic| obtain ⟨$(id stockName), out⟩ := out)
  evalTactic (← `(tactic|
    (clear $now $old
     intro $q $heap top thread $(id wasName) $(id nowName) $(id stillName) $(id sparesName) out
       frozen
     $first:tactic
     replace out := And.intro out True.intro
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id sparesName):ident out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     obtain ⟨$pat, -⟩ := out
     go_new)))

/-- Call a function with the given theorem and keep the caches and the answers. The names are
those of the new registers, the new memory and the result. Conditions of the theorem that are
not settled come first. -/
elab "go_stock " spec:term " with " q:ident heap:ident pat:rcasesPat : tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let some kept ← lastFact ``Stock | throwError "no hypothesis `Stock`"
  let others := (← getGoals).tail
  let now := mkIdent decl.userName
  let old := mkIdent kept.userName
  let rest ← applyWith (← getMainGoal) ``leads_stock
    [(`now, decl.toExpr), (`stock, kept.toExpr)] []
  let some call := rest.find? `call | throwError "no call"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [call]
  evalTactic (← `(tactic| apply $spec))
  let conditions ← getGoals
  let open_ ← settleCall now
    (conditions ++ [`stores, `inside, `top, `thread, `sub, `use, `cheap].filterMap rest.find?)
  finish now old next q heap pat true
  setGoals (open_ ++ (← getGoals) ++ others)

/-- Ask for the state of a deployment. The names are those of the new registers, the new memory
and the answer. Conditions that are not settled come first. -/
elab "go_ask " state:ident " with " q:ident heap:ident pat:rcasesPat : tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let some kept ← lastFact ``Stock | throwError "no hypothesis `Stock`"
  let others := (← getGoals).tail
  let now := mkIdent decl.userName
  let old := mkIdent kept.userName
  let answer ← withMainContext do getLocalDeclFromUserName state.getId
  let rest ← applyWith (← getMainGoal) ``leads_stockAsk
    [(`now, decl.toExpr), (`stock, kept.toExpr), (`state, answer.toExpr)] []
  let some next := rest.find? `next | throwError "no rest"
  let open_ ← settleCall now ([`at10, `at11, `at12, `stores, `inside, `link, `top, `thread, `deep,
    `sub, `use, `cheap, `spill].filterMap rest.find?)
  finish now old next q heap pat false
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.RV64.Go
