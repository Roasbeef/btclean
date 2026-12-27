import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.HoldCalls
import BtcLean.Impl.ISA.RV64.Chain.HoldMark
import BtcLean.Impl.ISA.RV64.Chain.HoldMemory

/-!
  # Automatic execution of the functions of a reorganization

  The predicate `HoldRun` describes a function between its calls. A theorem about a call
  takes such a state and gives the next one.

  * `hold_facts` lists the facts about the current memory that a run needs. The state has
    the name `run`.
  * `hold_call h with [x, …] out` calls a function with the theorem `h`, whose last premise is
    about the rest of the function. The names are those of the new objects, the new registers
    and the new memory. The pattern takes the result apart.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open Lean Elab Tactic
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- List the facts about the memory in the hypothesis `run`. -/
elab (name := holdFactsTactic) "hold_facts" : tactic => do
  let id := mkIdent
  clearNamed [`still, `skirts, `top, `apart]
  evalTactic (← `(tactic|
    (have $(id `still) := ($(id `run)).now.world.still
     have $(id `skirts) := ($(id `run)).now.skirts
     have $(id `top) := ($(id `run)).top
     have $(id `apart) := ($(id `run)).apart)))

/-- Call a function with the given theorem. Conditions that are not settled come first. -/
elab (name := holdCallTactic) "hold_call " spec:term " with " "[" names:ident,* "] "
    pat:rcasesPat : tactic => do
  let others := (← getGoals).tail
  setGoals [← getMainGoal]
  evalTactic (← `(tactic| refine $spec ?_))
  let goals ← getGoals
  let some last := goals.getLast? | throwError "no rest"
  setGoals goals.dropLast
  evalTactic (← `(tactic| all_goals go_side))
  let conditions ← getGoals
  setGoals [last]
  let id := mkIdent
  let names := names.getElems
  evalTactic (← `(tactic|
    (clear $(id `run)
     intro $[$names]* out $(id `run) $(id `spares) frozen
     replace out := And.intro out True.intro
     try simp only [↓readPut, readKnown] at out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     obtain ⟨$pat, -⟩ := out
     hold_facts)))
  setGoals (conditions ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.RV64.Chain
