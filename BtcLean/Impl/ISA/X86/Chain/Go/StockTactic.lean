import BtcLean.Impl.ISA.X86.Chain.Go.StockCall
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # Calls that keep the caches and the answers about soft forks on x86-64

  `xgo_call` forgets the state `Stock`, because it does not know that a function leaves the
  caches and the answers alone. The tactic of this file calls a function with the theorem
  `leads_stock`.

  * `xgo_stock h with q heap out` is `xgo_call h with q heap out` for a function that has a
    hypothesis `Stock`. It replaces this hypothesis, too. The hypothesis `gain` adds a new
    object to the ranges that the answers do not meet.
  * `xgo_ask state with q heap out` calls `deploymentState`. The hypothesis `state` is of the
    type `DeploymentOn`.
  * `xslot_first` puts the slot of the return address at the head of the ranges of `Now`
    again, where the lemmas about calls expect it. A new range goes in front of it.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.ISA.RV64.Go (applyWith clearNamed lastFact Now)
open BtcLean.Impl.ISA.Symbolic
open Wide

private def nowName : Name := `now
private def stockName : Name := `stock
private def wasName : Name := `was
private def stillName : Name := `still
private def gainName : Name := `gain
private def sparesName : Name := `spares

/-- The elements of a list expression and what is left behind them. -/
private partial def spine (e : Expr) : List Expr × Expr :=
  match e.consumeMData.app3? ``List.cons with
  | some (_, head, tail) =>
    let (heads, rest) := spine tail
    (head :: heads, rest)
  | none => ([], e)

/-- A list expression with these heads in front of `rest`. -/
private def listed (type : Expr) (heads : List Expr) (rest : Expr) : Expr :=
  heads.foldr (fun x xs => mkApp3 (mkConst ``List.cons [.zero]) type x xs) rest

/-- Move the slot of the stock to the head of the ranges of `Now`. -/
private def slotFirst : TacticM Unit := withMainContext do
  let some now ← lastFact ``Now | return
  let some kept ← lastFact ``Stock | return
  let slot := (← instantiateMVars kept.type).consumeMData.getAppArgs[5]!
  let state := (← instantiateMVars now.type).consumeMData
  let (heads, rest) := spine state.getAppArgs[6]!
  let some at_ := heads.idxOf? slot | return
  if at_ == 0 then return
  let type ← inferType slot
  let pre := heads.take at_
  let nil := mkApp (mkConst ``List.nil [.zero]) type
  let proof ← mkAppM ``Now.slot_front #[listed type pre nil, now.toExpr]
  let list := listed type (slot :: pre ++ heads.drop (at_ + 1)) rest
  let wanted := mkAppN state.getAppFn (state.getAppArgs.set! 6 list)
  let goal ← (← getMainGoal).replace now.fvarId (← mkExpectedTypeHint proof wanted) wanted
  replaceMainGoal [goal.mvarId]

/-- Put the slot of the return address at the head of the ranges of `Now`. -/
elab (name := xslotFirstTactic) "xslot_first" : tactic => slotFirst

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
     intro $q flags $heap top same forward $(id wasName) $(id nowName) $(id stillName)
       $(id sparesName) out frozen
     $first:tactic
     replace out := And.intro out True.intro
     try simp only [↓readPut, subLiteral, addLiterals, BitVec.add_assoc, BitVec.add_zero] at top
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id sparesName):ident out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     obtain ⟨$pat, -⟩ := out
     go_new)))
  slotFirst

/-- Call a function with the given theorem and keep the caches and the answers. The names are
those of the new registers, the new memory and the result. Conditions of the theorem that are
not settled come first. -/
elab (name := xgoStockTactic) "xgo_stock " spec:term " with " q:ident heap:ident pat:rcasesPat :
    tactic => do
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
    (conditions ++ [`stores, `inside, `top, `sub, `use, `cheap].filterMap rest.find?)
  finish now old next q heap pat true
  setGoals (open_ ++ (← getGoals) ++ others)

/-- Ask for the state of a deployment. The names are those of the new registers, the new memory
and the answer. Conditions that are not settled come first. -/
elab (name := xgoAskTactic) "xgo_ask " state:ident " with " q:ident heap:ident pat:rcasesPat :
    tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let some kept ← lastFact ``Stock | throwError "no hypothesis `Stock`"
  let others := (← getGoals).tail
  let now := mkIdent decl.userName
  let old := mkIdent kept.userName
  let answer ← withMainContext do getLocalDeclFromUserName state.getId
  let rest ← applyWith (← getMainGoal) ``leads_stockAsk
    [(`now, decl.toExpr), (`stock, kept.toExpr), (`state, answer.toExpr)] []
  let some next := rest.find? `next | throwError "no rest"
  let open_ ← settleCall now ([`at0, `at3, `at1, `stores, `inside, `link, `high, `spot, `clear,
    `forward, `low_zero, `high_zero, `top, `thread, `deep, `sub, `use, `cheap,
    `spill].filterMap rest.find?)
  finish now old next q heap pat false
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.Go
