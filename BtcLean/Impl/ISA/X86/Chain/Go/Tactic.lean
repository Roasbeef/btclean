import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # Automatic execution of Go functions on x86-64

  These tactics prove theorems of the form

      Ready G S r m rs l depth cost → … →
        Leads G.p G.lib ⟨address, r, f, m, fs⟩
          (Returned G ⟨address, r, f, m, fs⟩ rs cost out)

  about the linked code. The hypotheses `Linked p images m` name the images
  that a run may enter.

  * `xgo_start n` opens a frame of `n` bytes. This includes the saved frame
    pointer. The run needs eight more bytes of stack for return addresses.
  * `xgo_run` executes up to a call, a return or an undecided branch.
    `xgo_run j` also stops in front of the offset `j`.
  * `xgo_call h with q heap out` calls a function with the theorem `h`.
  * `xgo_meet x [i, …] with q heap` joins the two sides of a write barrier at
    the address `x`. Only the listed registers keep their values.
  * `xgo_return` closes a return.

  The hypotheses `now`, `still`, `spares` and `skirts` describe the current
  memory. The tactics replace them at each call.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.ISA.RV64.Go (applyWith clearNamed imageRange lastFact splitReady Now Scratch)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A proof that the image with this address is loaded, with the range of the
image. -/
def loadedAt (at_ : Nat) : MetaM (Option (Expr × Nat × Nat)) := do
  for decl in (← getLCtx).decls.toList.reduceOption.reverse do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    match_expr type with
    | Loaded _ i _ =>
      if let some (start, size) ← imageRange i then
        if start ≤ at_ && at_ < start + size then return some (decl.toExpr, start, size)
    | Linked family _ images _ =>
      let .const name levels := (← whnfR family) | continue
      let some (.inductInfo info) := (← getEnv).find? name | continue
      for ctor in info.ctors do
        let k := mkConst ctor levels
        if let some (start, size) ← imageRange (mkApp images k) then
          if start ≤ at_ && at_ < start + size then
            return some (mkApp decl.toExpr k, start, size)
    | _ => continue
  return none

/-- The parts of the state in a goal about a run. -/
def stateOf (goal : MVarId) : MetaM (Option (Expr × Expr)) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let_expr Leads _ _ state _ := target | return none
  let_expr BtcLean.Impl.ISA.X86.State.mk pc r _ _ _ := ← whnfR state | return none
  return some (pc, r)

/-- The address of the state in a goal about a run. -/
def programCounter (goal : MVarId) : MetaM (Option Nat) := do
  let some (pc, _) ← stateOf goal | return none
  goal.withContext (wordLit? pc)

/-- Execute one stretch of the image that has the current address. -/
def runStretch (joins : List Nat) : TacticM (Option (Nat × Nat)) := do
  let goal ← getMainGoal
  let some at_ ← programCounter goal | return none
  let some (proof, start, size) ← goal.withContext (loadedAt at_) | return none
  let name := `running
  let next ← goal.withContext do
    let type ← instantiateMVars (← inferType proof)
    (← goal.assert name type proof).intro1P
  let others := (← getGoals).tail
  setGoals [next.2]
  let id := mkIdent name
  let cuts := (joins.filterMap fun j =>
    if start ≤ j && j < start + size then some (Syntax.mkNumLit (toString (j - start)))
    else none).toArray
  evalTactic (← `(tactic| x_run $id $cuts*))
  let goals ← (← getGoals).mapM fun goal => goal.withContext do
    match (← getLCtx).findFromUserName? name with
    | some decl => goal.tryClear decl.fvarId
    | none => pure goal
  setGoals (goals ++ others)
  return some (start, size)

/-- Execute up to a call, a return, an undecided branch or one of the listed
offsets of the current function. -/
elab "xgo_run" joins:(ppSpace num)* : tactic => do
  let some at_ ← programCounter (← getMainGoal) | throwError "the address is not a literal"
  let some (_, start, _) ← (← getMainGoal).withContext (loadedAt at_)
    | throwError "no image has the address {at_}"
  let cuts := joins.toList.map fun j => start + j.raw.toNat
  let mut fuel := 200
  while fuel > 0 do
    fuel := fuel - 1
    let some (start, size) ← runStretch cuts | throwError "no image has the current address"
    let some at_ ← programCounter (← getMainGoal) | return
    if cuts.contains at_ then return
    unless start < at_ && at_ < start + size do return
  throwError "the run does not end"

/-- Settle a condition of a function theorem at a call. -/
macro (name := xgoSideTactic) "xgo_side" : tactic => `(tactic|
  (try simp only [↓readPut, readKnown, readMemory, subLiteral, addLiterals, BitVec.add_assoc,
      BitVec.add_zero, Forward]) <;> first
    | with_reducible assumption
    | go_separate
    | region
    | omega
    | decide
    | with_reducible rfl
    | (simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]; done)
    | skip)

/-- Open the frame of a function and pass the check of the stack bound. A function
with a very small frame has no check. -/
elab "xgo_start " n:num : tactic => do
  let some decl ← lastFact ``Ready | throwError "no hypothesis `Ready`"
  let ready := mkIdent decl.userName
  let type := (← instantiateMVars decl.type).consumeMData
  let depth := type.getAppArgs[6]!
  let size := n.getNat + 8
  let less ← withMainContext do
    match_expr depth with
    | HAdd.hAdd _ _ _ _ a b =>
      let some k ← getNatValue? b | throwError "unknown stack depth {depth}"
      if k < size then throwError "the frame does not fit"
      if k = size then PrettyPrinter.delab a else
        let rest := Syntax.mkNumLit (toString (k - size))
        `($(← PrettyPrinter.delab a) + $rest)
    | _ => throwError "unknown stack depth {depth}"
  let id := mkIdent
  let n := Syntax.mkNumLit (toString size)
  evalTactic (← `(tactic|
    (have $(id `now) := Ready.enter $ready (n := $n) (d := $less) (by omega) (by decide) rfl
     have $(id `skirts) := ($(id `now)).skirts
     have $(id `away) := Ready.frame $ready (n := $n) (by omega)
     have $(id `still) := ($(id `now)).world.still
     have $(id `guard) := ($ready).guard
     have $(id `guard_in) := ($ready).guard_in
     have $(id `thread) := ($ready).thread
     have $(id `forward) := ($ready).forward
     have $(id `low_zero) := ($ready).zero.1
     have $(id `high_zero) := ($ready).zero.2
     have $(id `link) := ($ready).link
     have $(id `clear) := ($ready).clear
     have $(id `top) := ($ready).top
     have $(id `below) := Ready.below $ready (n := $n) (by omega) (by decide)
     have $(id `frame) := Ready.owned $ready (n := $n) (by omega) (by decide)
     simp only [subLiteral, List.cons_append, List.nil_append] at $(id `now):ident
     simp only [subLiteral] at $(id `skirts):ident
     simp only [subLiteral, List.cons_append, List.nil_append] at $(id `away):ident
     simp only [subLiteral] at $(id `frame):ident $(id `below):ident
     xgo_run
     first
       | rw [ite_eq_right (Nat.not_le.mpr (Ready.bound $ready (by omega)))]
       | rw [ite_eq_right (Nat.not_le.mpr
           (Ready.bound_below $ready (n := $n - 136) rfl (by omega)))]
       | skip)))
  splitReady ready type

/-- Settle the conditions of a call. -/
def settleCall (now : Ident) (goals : List MVarId) : TacticM (List MVarId) := do
  let mut open_ := []
  for goal in goals do
    if ← goal.isAssigned then continue
    setGoals [goal]
    let type := (← goal.withContext <| instantiateMVars (← goal.getType)).consumeMData
    if type.isAppOf ``Ready then
      evalTactic (← `(tactic|
        (refine leads_ready $now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> xgo_side)))
    else
      evalTactic (← `(tactic| xgo_side))
    open_ := open_ ++ (← getGoals)
  return open_

/-- Call a function with the given theorem. The names are those of the new
registers, the new memory and the result. Conditions of the theorem that are
not settled come first. -/
elab "xgo_call " spec:term " with " q:ident heap:ident pat:rcasesPat : tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let others := (← getGoals).tail
  let now := mkIdent decl.userName
  let rest ← applyWith (← getMainGoal) ``leads_go [(`now, decl.toExpr)] []
  let some call := rest.find? `call | throwError "no call"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [call]
  evalTactic (← `(tactic| apply $spec))
  let conditions ← getGoals
  let open_ ← settleCall now
    (conditions ++ [`stores, `top, `sub, `cheap].filterMap rest.find?)
  setGoals [next]
  clearNamed [`still]
  let id := mkIdent
  evalTactic (← `(tactic|
    (clear $now
     intro $q flags $heap top same forward $(id `was) $(id `now) $(id `still) $(id `spares) out
       frozen
     replace out := And.intro out True.intro
     try simp only [↓readPut, subLiteral, addLiterals, BitVec.add_assoc, BitVec.add_zero] at top
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id `spares):ident out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     obtain ⟨$pat, -⟩ := out
     go_new)))
  setGoals (open_ ++ (← getGoals) ++ others)

/-- Close a return. The hypothesis `made` lists the new ranges. What remains
is the claim about the result. -/
elab (name := xgoReturnTactic) "xgo_return" : tactic => do
  let id := mkIdent
  evalTactic (← `(tactic|
    (refine leads_leave $(id `now) (by region)
       (by first | with_reducible rfl | (simp only [readMemory]; done) | x_side)
       (by simp only [↓readPut, readKnown, addLiterals, subLiteral, BitVec.add_assoc,
         BitVec.add_zero]) (by x_keeps) (by x_side) ?_
     intro $(id `made):ident
     try simp only [↓readPut, readKnown])))

/-- The entries of the buffer of the write barrier. -/
def barrierEntries : List (Nat × Name) :=
  [(0x4901e0, ``Runtime.barrier1), (0x490200, ``Runtime.barrier2),
    (0x490220, ``Runtime.barrier3), (0x490240, ``Runtime.barrier4),
    (0x490260, ``Runtime.barrier5)]

/-- Prove that the listed registers have their values where the paths meet. -/
macro (name := xgoValuesTactic) "xgo_values" : tactic => `(tactic|
  (beta_reduce
   repeat' apply And.intro
   all_goals first
     | exact True.intro
     | (simp only [↓readPut, readKnown, readMemory, addLiterals, subLiteral, BitVec.add_assoc,
         BitVec.add_zero]; done)
     | with_reducible assumption
     | with_reducible rfl
     | (x_side; done)))

/-- Run one side of a branch up to the address where the sides meet. The claim
about the registers is `keep`. -/
partial def runSide (stop : Nat) (keep : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  match ← programCounter goal with
  | none =>
    evalTactic (← `(tactic| refine leads_branch (fun _ => ?_) (fun _ => ?_)))
    let sides ← getGoals
    let mut open_ := []
    for side in sides do
      setGoals [side]
      runSide stop keep
      open_ := open_ ++ (← getGoals)
    setGoals open_
  | some at_ =>
    if at_ = stop then
      let some now ← lastFact ``Now | throwError "no hypothesis `Now`"
      let spot ← lastFact ``Scratch
      let rest ← match spot with
        | none => applyWith goal ``leads_met [(`now, now.toExpr), (`rest, keep)] []
        | some spot => do
          let some spares ← lastFact ``Spares | throwError "no hypothesis `Spares`"
          applyWith goal ``leads_met_scratch [(`now, now.toExpr), (`rest, keep),
            (`spot, spot.toExpr), (`spares, spares.toExpr)] []
      let mut open_ := []
      for (name, goal) in rest do
        setGoals [goal]
        match name with
        | `stores | `push => evalTactic (← `(tactic| region))
        | `keep => evalTactic (← `(tactic| xgo_values))
        | _ => evalTactic (← `(tactic| rfl))
        open_ := open_ ++ (← getGoals)
      setGoals open_
    else if let some (_, rule) := barrierEntries.find? (·.1 == at_) then
      let some rt ← lastFact ``Runtime | throwError "no hypothesis `Runtime`"
      let entry := mkIdent rule
      let library := mkIdent rt.userName
      evalTactic (← `(tactic|
        (xgo_call $entry $library _ _ _ _ _ with q heap ⟨kept, own, spot⟩
         have aside := Now.scratch_away $(mkIdent `now) spot)))
      runSide stop keep
    else
      let some _ ← runStretch [stop] | throwError "no image has the address {at_}"
      runSide stop keep

/-- The two sides of a write barrier meet at the given address. The rest of
the run knows the listed registers and the ranges that calls leave alone. An
entry `i ↦ v` also names the value of the register. -/
elab "xgo_meet " stop:num " [" items:RV64.Go.meetItem,* "]" " with " q:ident heap:ident :
    tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let goal ← getMainGoal
  let others := (← getGoals).tail
  let some (_, r) ← stateOf goal | throwError "expected a run"
  let word := mkConst ``BtcLean.Impl.Btcd.RiscV.Word
  let keep ← goal.withContext do
    let mut pairs := #[]
    for j in [4, 5, 14, 46, 47] do
      pairs := pairs.push (j, (← registerValue r j).1)
    for item in items.getElems do
      match item with
      | `(RV64.Go.meetItem| $j:num) =>
        pairs := pairs.push (j.getNat, (← registerValue r j.getNat).1)
      | `(RV64.Go.meetItem| $j:num ↦ $v:term) =>
        let v ← Term.elabTermEnsuringType v word
        Term.synthesizeSyntheticMVarsNoPostponing
        pairs := pairs.push (j.getNat, ← instantiateMVars v)
      | _ => throwUnsupportedSyntax
    withLocalDeclD `q (← mkArrow (mkConst ``Nat) word) fun q => do
      let mut claim := mkApp (mkConst ``Forward) q
      for (j, v) in pairs.reverse do
        claim := mkAnd (← mkEq (mkApp q (mkNatLit j)) v) claim
      mkLambdaFVars #[q] claim
  let rest ← applyWith goal ``leads_meet
    [(`_now, decl.toExpr), (`at_, mkWord stop.getNat), (`rest, keep)] []
  let some path := rest.find? `path | throwError "no path"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [path]
  runSide stop.getNat keep
  let open_ ← getGoals
  setGoals [next]
  let id := mkIdent
  evalTactic (← `(tactic| intro $q flags $heap keep))
  evalTactic (← `(tactic| beta_reduce at keep))
  for _ in [0:items.getElems.size + 5] do
    evalTactic (← `(tactic| obtain ⟨known, keep⟩ := keep))
  clearNamed [`now, `still]
  evalTactic (← `(tactic|
    (intro $(id `now) $(id `still) $(id `spares) frozen
     try simp only [subLiteral, addLiterals, BitVec.add_assoc] at $(id `spares):ident
     x_transport frozen)))
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.Go
