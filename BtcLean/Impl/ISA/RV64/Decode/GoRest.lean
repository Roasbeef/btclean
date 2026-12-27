import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # A tactic for the rest of a Go function

  The proof of a long function has several theorems. The first one starts at the
  entry with `go_start n`. The others start in the middle with `go_rest n`. This
  tactic brings the facts about the frame of `n` bytes back. It expects the
  hypotheses `ready` about the entry and `now` about the current memory.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open Lean Meta Elab Tactic
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- Bring the facts about the frame of a running function back. -/
elab "go_rest " n:num : tactic => do
  let some decl ← lastFact ``Ready | throwError "no hypothesis `Ready`"
  let ready := mkIdent decl.userName
  let type := (← instantiateMVars decl.type).consumeMData
  let id := mkIdent
  evalTactic (← `(tactic|
    (have $(id `skirts) := ($(id `now)).skirts
     have $(id `away) := Ready.frame $ready (n := $n) (by omega)
     have $(id `still) := ($(id `now)).world.still
     have $(id `thread) := ($ready).thread
     have $(id `link) := ($ready).link
     have $(id `frame) := Stack.owned ($ready).stack (n := $n) (by omega) (by decide)
     simp only [subLiteral, List.cons_append, List.nil_append] at $(id `away):ident
     simp only [subLiteral] at $(id `frame):ident)))
  splitReady ready type

end BtcLean.Impl.ISA.RV64.Decode
