import BtcLean.Impl.ISA.RV64.Chain.BestCalls
import BtcLean.Impl.ISA.RV64.Chain.BestFlush
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf

/-!
  # Automatic execution of connectBestChain

  The predicate `BestRun` describes the function between its calls. A theorem about a call
  takes such a state and gives the next one.

  * `best_facts` lists the facts about the current memory that a run needs. The state has
    the name `run`.
  * `best_call h with q heap out` calls a function with the theorem `h`, whose last
    premise is about the rest of the function.
  * `best_turn h with s c q heap out` does the same if the storage or the coins can change.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open Lean Elab Tactic
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- List the facts about the memory in the hypothesis `run`. -/
elab (name := bestFactsTactic) "best_facts" : tactic => do
  let id := mkIdent
  clearNamed [`still, `skirts, `top, `slots, `b₁, `b₂, `b₃, `b₄, `b₅, `b₆]
  evalTactic (← `(tactic|
    (have $(id `still) := ($(id `run)).now.world.still
     have $(id `skirts) := ($(id `run)).now.skirts
     have $(id `top) := ($(id `run)).top
     obtain ⟨$(id `b₁), $(id `b₂), $(id `b₃), $(id `b₄), $(id `b₅), $(id `b₆)⟩ :=
       ($(id `run)).slots)))

/-- The first steps behind a call. The names of the new objects come first. -/
private def bestStep (spec : Term) (names : Array Ident) (pat : TSyntax `rcasesPat) :
    TacticM Unit := do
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
  evalTactic (← `(tactic|
    (clear $(id `run)
     intro $[$names]* out $(id `run) $(id `same) frozen
     replace out := And.intro out True.intro
     try simp only [↓readPut, readKnown] at out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     obtain ⟨$pat, -⟩ := out
     best_facts)))
  setGoals (conditions ++ (← getGoals) ++ others)

/-- Call a function with the given theorem. The names are those of the new registers, the
new memory and the result. Conditions that are not settled come first. -/
elab (name := bestCallTactic) "best_call " spec:term " with " q:ident heap:ident
    pat:rcasesPat : tactic => bestStep spec #[q, heap] pat

/-- Call a function that may change the storage and the coins. Their names come first. -/
elab (name := bestTurnTactic) "best_turn " spec:term " with " s:ident c:ident q:ident heap:ident
    pat:rcasesPat : tactic => bestStep spec #[s, c, q, heap] pat

end BtcLean.Impl.ISA.RV64.Chain
