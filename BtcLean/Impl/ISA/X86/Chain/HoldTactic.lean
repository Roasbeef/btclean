import BtcLean.Impl.ISA.X86.Chain.HoldBarrier
import BtcLean.Impl.ISA.X86.Chain.HoldCalls
import BtcLean.Impl.ISA.X86.Chain.HoldMark
import BtcLean.Impl.ISA.X86.Chain.HoldMemory

/-!
  # Automatic execution of the functions of a reorganization on x86-64

  The predicate `HoldRun` describes a function between its calls. At a call, the function has
  written the return address, and `HoldRun.enter` gives the state `HoldCall` of the callee. A
  theorem about a call takes such a state and gives the next `HoldRun`.

  * `x_hold_facts` lists the facts about the current state that a run needs. The state has the
    name `run`.
  * `x_hold_call h with [x, …] out` calls a function with the theorem `h`, whose last premise is
    about the rest of the function. The names are those of the new objects, the new registers,
    the new flags and the new memory. The pattern takes the result apart.
  * `x_hold_stores` proves that the function has written its own ranges only. A hypothesis with
    the name `cover` can list parts of them.
  * `x_hold_meet 0xADDR [i, …] with q heap` joins the two paths of a write barrier at the given
    address. Only the listed registers and the fixed registers keep their values. An entry
    `i ↦ v` also names the value.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (clearNamed lastFact meetItem Scratch)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- List the facts about the state in the hypothesis `run`. The registers R14 and XMM15 keep
their values in a write barrier, so their old facts stay useful there. -/
private def listFacts (barrier : Bool) : TacticM Unit := do
  let id := mkIdent
  clearNamed [`still, `skirts, `top, `apart, `forward]
  evalTactic (← `(tactic|
    (have $(id `still) := ($(id `run)).now.world.still
     have $(id `skirts) := ($(id `run)).now.skirts
     have $(id `apart) := ($(id `run)).apart
     have $(id `top) := ($(id `run)).regs.top
     have $(id `forward) := ($(id `run)).regs.forward)))
  unless barrier do
    clearNamed [`thread, `low_zero, `high_zero]
    evalTactic (← `(tactic|
      (have $(id `thread) := ($(id `run)).regs.thread
       have $(id `low_zero) := ($(id `run)).regs.low
       have $(id `high_zero) := ($(id `run)).regs.high)))

/-- List the facts about the state in the hypothesis `run`. -/
elab (name := holdFactsTactic) "x_hold_facts" : tactic => listFacts false

/-- Prove that the function has written its own ranges only. The hypothesis `cover` lists
parts of these ranges. -/
elab (name := holdStoresTactic) "x_hold_stores" : tactic => do
  evalTactic (← `(tactic| first
    | region
    | (refine Changes.parts ?_ $(mkIdent `cover); region)))

/-- Settle a condition of a theorem about a call. It may be about the current memory. -/
macro (name := holdSideTactic) "x_hold_side" : tactic => `(tactic|
  first
    | (hold_regs; done)
    | (xgo_side <;> first
      | (simp only [readMemory]; done)
      | x_hold_stores
      | skip))

/-- Call a function with the given theorem. Conditions that are not settled come first. -/
elab (name := holdCallTactic) "x_hold_call " spec:term " with " "[" names:ident,* "] "
    pat:rcasesPat : tactic => do
  let others := (← getGoals).tail
  setGoals [← getMainGoal]
  evalTactic (← `(tactic| refine $spec ?_))
  let goals ← getGoals
  let some last := goals.getLast? | throwError "no rest"
  setGoals goals.dropLast
  evalTactic (← `(tactic| all_goals x_hold_side))
  let conditions ← getGoals
  setGoals [last]
  let id := mkIdent
  let names := names.getElems
  evalTactic (← `(tactic|
    (clear $(id `run)
     intro $[$names]* out $(id `run) $(id `spares) frozen
     replace out := And.intro out True.intro
     try simp only [↓readPut, readKnown] at out
     try simp only [↓readPut, readKnown, BitVec.add_assoc, addLiterals] at $(id `spares):ident
     try dsimp only at $(id `run):ident
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     obtain ⟨$pat, -⟩ := out
     x_hold_facts)))
  setGoals (conditions ++ (← getGoals) ++ others)

/-- The last hypothesis with the given head. -/
private def holdFact (head : Name) : TacticM Ident := do
  let some decl ← lastFact head | throwError "no hypothesis `{head}`"
  return mkIdent decl.userName

/-- Run one path of a write barrier up to the address where the paths meet. -/
private partial def runHoldSide (stop : Nat) : TacticM Unit := do
  let goal ← getMainGoal
  let id := mkIdent
  let run := id `run
  let lib ← holdFact ``IndexLibrary
  let coins ← holdFact ``CoinLibrary
  match ← programCounter goal with
  | none =>
    evalTactic (← `(tactic| refine leads_branch (fun _ => ?_) (fun _ => ?_)))
    let mut open_ := []
    for side in ← getGoals do
      setGoals [side]
      runHoldSide stop
      open_ := open_ ++ (← getGoals)
    setGoals open_
  | some at_ =>
    if at_ = stop then
      match ← lastFact ``Scratch with
      | none =>
        evalTactic (← `(tactic| refine HoldRun.met $run $lib $coins (by hold_regs) ?_ rfl))
      | some spot =>
        let spot := mkIdent spot.userName
        evalTactic (← `(tactic| refine HoldRun.met_scratch $run $lib $coins $(id `spares)
          (by region) $spot (by region) (by hold_regs) ?_ rfl))
      evalTactic (← `(tactic| all_goals xgo_values))
    else if let some (_, rule) := barrierEntries.find? (·.1 == at_) then
      let entry := mkIdent rule
      let library ← holdFact ``Runtime
      evalTactic (← `(tactic|
        (refine HoldCall.barrier (HoldRun.enter $run $lib $coins (by x_hold_stores) (by hold_regs)
           (by x_hold_side)) $lib $coins ($entry $library) (by region) (by omega) ?_
         clear $run
         intro q g heap kept own spot $run:ident $(id `spares) frozen
         x_transport frozen
         try simp only [↓readPut, readKnown, readMemory]
         have aside := HoldCore.aside ($run).toHoldRun spot)))
      listFacts true
      runHoldSide stop
    else
      let some _ ← runStretch [stop] | throwError "no image has the address {at_}"
      runHoldSide stop

/-- The two paths of a write barrier meet at the given address. -/
elab (name := holdMeetTactic) "x_hold_meet " stop:num " [" items:meetItem,* "]" " with " q:ident
    heap:ident : tactic => do
  let goal ← getMainGoal
  let others := (← getGoals).tail
  let id := mkIdent
  let some (_, r) ← stateOf goal | throwError "expected a run"
  let keep ← goal.withContext do
    let mut pairs := #[]
    for item in items.getElems do
      match item with
      | `(meetItem| $j:num) => pairs := pairs.push (j.getNat, (← registerValue r j.getNat).1)
      | `(meetItem| $j:num ↦ $v:term) =>
        let v ← Term.elabTermEnsuringType v (mkConst ``Word)
        Term.synthesizeSyntheticMVarsNoPostponing
        pairs := pairs.push (j.getNat, ← instantiateMVars v)
      | _ => throwUnsupportedSyntax
    withLocalDeclD `q (← mkArrow (mkConst ``Nat) (mkConst ``Word)) fun q => do
      let mut claim := mkConst ``True
      for (j, v) in pairs.reverse do
        claim := mkAnd (← mkEq (mkApp q (mkNatLit j)) v) claim
      mkLambdaFVars #[q] claim
  let keep ← goal.withContext (Term.exprToSyntax keep)
  let lib ← holdFact ``IndexLibrary
  let coins ← holdFact ``CoinLibrary
  setGoals [goal]
  evalTactic (← `(tactic| refine HoldRun.meet (at_ := $(quote stop.getNat)) (rest := $keep)
    $(id `run) $lib $coins ?_ ?_ ?_ ?_))
  let [stores, regs, path, next] ← getGoals | throwError "unexpected goals"
  setGoals [stores]
  evalTactic (← `(tactic| x_hold_stores))
  setGoals [regs]
  evalTactic (← `(tactic| hold_regs))
  let open₁ ← getGoals
  setGoals [path]
  evalTactic (← `(tactic| (clear $(id `run); intro $(id `run):ident)))
  runHoldSide stop.getNat
  let open₂ ← getGoals
  setGoals [next]
  evalTactic (← `(tactic| (clear $(id `run); intro $q g $heap keep; beta_reduce at keep)))
  for _ in [0:items.getElems.size] do
    evalTactic (← `(tactic| obtain ⟨known, keep⟩ := keep))
  evalTactic (← `(tactic|
    (clear keep
     intro $(id `run) $(id `spares) frozen
     x_transport frozen
     x_hold_facts)))
  setGoals (open₁ ++ open₂ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.Chain
