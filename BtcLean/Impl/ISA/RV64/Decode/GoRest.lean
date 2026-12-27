import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # Tactics for the rest of a Go function

  The proof of a long function has several theorems. The first one starts at the
  entry with `go_start n`. The others start in the middle with `go_rest n`. This
  tactic brings the facts about the frame of `n` bytes back. It expects the
  hypotheses `ready` about the entry and `now` about the current memory.

  The tactic `go_args` settles the conditions on the arguments of `Sprintf`. The
  arguments are numbers of one or eight bytes.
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

/-- Settle a condition on the arguments of `Sprintf`. All of them are numbers of
one or eight bytes. -/
macro (name := goArgs) "go_args" : tactic => `(tactic| first
  | (simp only [Nat.reduceMul]; region; done)
  | (intro i lt
     interval_cases i <;>
       simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, addLiterals,
         BitVec.add_zero] <;>
       first
       | exact .number _ 8 (by decide) (by region) (by region)
       | exact .number _ 1 (by decide) (by region) (by region)))

end BtcLean.Impl.ISA.RV64.Decode
