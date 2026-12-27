import BtcLean.Impl.ISA.X86.Chain.Go.Boxes
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # Calls that keep the cached ids on x86-64

  `xgo_call` forgets the state `Boxes` of the cached ids, because it does not
  know that a function leaves them alone. The tactic of this file calls a
  function with the theorem `leads_boxes`.

  * `xgo_boxes h with q heap out` is `xgo_call h with q heap out` for a function
    that has a hypothesis `Boxes`. It replaces this hypothesis, too.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.ISA.RV64.Go (applyWith clearNamed lastFact Now Boxes)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- Call a function with the given theorem and keep the state of the cached
ids. The names are those of the new registers, the new memory and the result.
Conditions of the theorem that are not settled come first. -/
elab (name := xgoBoxesTactic) "xgo_boxes " spec:term " with " q:ident heap:ident pat:rcasesPat :
    tactic => do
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
    (conditions ++ [`stores, `inside, `top, `sub, `use, `cheap].filterMap rest.find?)
  setGoals [next]
  clearNamed [`still]
  let id := mkIdent
  evalTactic (← `(tactic|
    (clear $now $old
     intro $q flags $heap top same forward $(id `was) $(id `now) $(id `still) $(id `spares) out
       frozen
     obtain ⟨$(id `boxes), out⟩ := out
     replace out := And.intro out True.intro
     try simp only [↓readPut, subLiteral, addLiterals, BitVec.add_assoc, BitVec.add_zero] at top
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id `spares):ident out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     obtain ⟨$pat, -⟩ := out
     go_new)))
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.Go
