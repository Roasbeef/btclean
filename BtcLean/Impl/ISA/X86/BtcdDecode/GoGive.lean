import BtcLean.Impl.ISA.RV64.Decode.Chunk
import BtcLean.Impl.ISA.X86.BtcdDecode.Give

/-!
  # A tactic for calls that give objects away on x86-64

  The tactic `xgo_give pool rest h with q heap pat` calls a function with the
  theorem `h`. The function gives the front of the pool away. The rest of the
  caller may give away the ranges `rest`.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open Lean Meta Elab Tactic
open BtcLean.Impl.ISA.RV64.Go (lastFact clearNamed applyWith Now Pool)
open BtcLean.Impl.ISA.RV64.Decode (Chunk)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.Go Wide

/-- Settle the conditions of such a call. The callee can rely on the front of the
pool. -/
def settleGive (now pool : Ident) (goals : List MVarId) : TacticM (List MVarId) := do
  let mut open_ := []
  for goal in goals do
    if ← goal.isAssigned then continue
    setGoals [goal]
    let type := (← goal.withContext <| instantiateMVars (← goal.getType)).consumeMData
    if type.isAppOf ``Ready then
      evalTactic (← `(tactic|
        (have both := Now.with_pool $now (Pool.split $pool).1
         simp only [Chunk.ranges, List.cons_append, List.nil_append] at both ⊢
         refine leads_ready both ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> xgo_side)))
    else
      evalTactic (← `(tactic| try xgo_side))
    open_ := open_ ++ (← getGoals)
  return open_

/-- Call a function that gives objects of the pool away. -/
elab "xgo_give " pool:ident left:term:max spec:term " with " q:ident heap:ident pat:rcasesPat :
    tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let others := (← getGoals).tail
  let now := mkIdent decl.userName
  let goal ← getMainGoal
  let owned ← goal.withContext do getLocalDeclFromUserName pool.getId
  let left ← goal.withContext do
    let left ← Term.elabTermEnsuringType left (← mkAppM ``List #[← mkAppM ``Prod
      #[mkConst ``BtcLean.Impl.Btcd.RiscV.Word, mkConst ``Nat]])
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars left
  let rest ← applyWith goal ``leads_give
    [(`now, decl.toExpr), (`pool, owned.toExpr), (`given', left)] []
  let some call := rest.find? `call | throwError "no call"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [call]
  evalTactic (← `(tactic| apply $spec))
  let conditions ← getGoals
  let open_ ← settleGive now pool
    (conditions ++ [`stores, `top, `sub, `use, `inner, `cheap].filterMap rest.find?)
  for goal in [`link, `home, `clear].filterMap rest.find? do
    if ← goal.isAssigned then continue
    setGoals [goal]
    evalTactic (← `(tactic| try first
      | (with_reducible assumption)
      | (simp; done)
      | (region; done)
      | (x_fact; done)))
  let mut more := [`far, `off, `cover, `wider, `link, `home, `clear].filterMap rest.find?
  more ← more.filterM fun goal => return !(← goal.isAssigned)
  setGoals [next]
  clearNamed [`still]
  let id := mkIdent
  evalTactic (← `(tactic|
    (clear $now $pool
     intro $q flags $heap top same forward $(id `now) $(id `still) $(id `spares) $pool
       $(id `bytes) out frozen
     replace out := And.intro out True.intro
     try simp only [↓readPut, subLiteral, addLiterals, BitVec.add_assoc, BitVec.add_zero] at top
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id `spares):ident out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     obtain ⟨$pat, -⟩ := out
     go_new)))
  setGoals (open_ ++ more ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.BtcdDecode
