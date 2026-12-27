import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # Go functions without a frame on x86-64

  A small function that calls nothing opens no frame. The tactic `xgo_leaf`
  takes the place of `xgo_start` for it.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.ISA.RV64.Go (lastFact)
open BtcLean.Impl.ISA.Symbolic

/-- Enter a function that opens no frame. -/
elab (name := xgoLeafTactic) "xgo_leaf" : tactic => do
  let some decl ← lastFact ``Ready | throwError "no hypothesis `Ready`"
  let ready := mkIdent decl.userName
  let depth ← withMainContext do
    PrettyPrinter.delab (← instantiateMVars decl.type).consumeMData.getAppArgs[6]!
  let id := mkIdent
  evalTactic (← `(tactic|
    (have $(id `now) := Ready.enter $ready (n := 0) (d := $depth) (sp := _) (by omega) (by decide)
       (BitVec.sub_zero _).symm
     have $(id `still) := ($(id `now)).world.still
     have $(id `thread) := ($ready).thread
     have $(id `forward) := ($ready).forward
     have $(id `low_zero) := ($ready).zero.1
     have $(id `high_zero) := ($ready).zero.2
     have $(id `link) := ($ready).link
     have $(id `clear) := ($ready).clear
     have $(id `top) := ($ready).top)))

end BtcLean.Impl.ISA.X86.Go
