import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# The frame of `ConnectBlock`

The function has a frame of 3120 bytes. This module names the parts that the loop over the
transactions leaves alone, the parts that it updates, and the parts that any call may use.

Checked claims:

* `connectScratch_part`: the parts for calls are in the stack.
* `scratch_calls`, `scratch_locals`, `scratch_objects`: a range in one of these parts.
* `connectScratch_apart`: they are apart from all other parts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {r : Nat → Word}

/-- Prove a claim about each range of a literal list. The term proves the conjunction. -/
macro (name := rvEachTactic) "rv_each " all:term : tactic => `(tactic|
  (simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
     false_implies, implies_true, and_true]
   exact $all))

/-- The stack of `ConnectBlock` and of the functions that it calls: the frame and 1 MiB. -/
abbrev connectStack (r : Nat → Word) : Word × Nat := (r 2 - 1051696#64, 1051696)

/-- The parts of the frame that the loop does not change: the address of the object, the arguments
and the options, the addresses of local objects, the vector of the data for the script checks, and
the saved registers with the guard. -/
def connectFixed (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 3096#64, 8), (r 2 - 3056#64, 64), (r 2 - 2984#64, 56), (r 2 - 2920#64, 8),
    (r 2 - 2200#64, 24), (r 2 - 120#64, 120)]

/-- The parts of the frame that the loop updates: the index, the cost, the fees, the vector of the
undo data and the vector of the heights. -/
def connectVaried (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 3104#64, 8), (r 2 - 3072#64, 8), (r 2 - 2992#64, 8), (r 2 - 2224#64, 24),
    (r 2 - 2176#64, 24)]

/-- The numbers among them. -/
abbrev connectNumbers (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 3104#64, 8), (r 2 - 3072#64, 8), (r 2 - 2992#64, 8)]

/-- The parts of the stack that a call in the loop may use. -/
def connectScratch (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 1051696#64, 1048592), (r 2 - 3088#64, 16), (r 2 - 3064#64, 8), (r 2 - 2912#64, 688),
    (r 2 - 2152#64, 2032)]

/-- The parts for calls are in the stack. -/
theorem connectScratch_part : ∀ z ∈ connectScratch r, Part z (connectStack r) := by
  simp only [connectScratch, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨by region, by region, by region, by region, by region⟩

/-- A range in the stack of the called functions. -/
theorem scratch_calls {q : Word × Nat} (part : Part q (r 2 - 1051696#64, 1048592)) :
    ∃ z ∈ connectScratch r, Part q z := ⟨_, .head _, part⟩

/-- A range among the first local objects, such as the fee. -/
theorem scratch_locals {q : Word × Nat} (part : Part q (r 2 - 2912#64, 688)) :
    ∃ z ∈ connectScratch r, Part q z := ⟨_, .tail _ (.tail _ (.tail _ (.head _))), part⟩

/-- A range among the later local objects, such as the state object of the transaction. -/
theorem scratch_objects {q : Word × Nat} (part : Part q (r 2 - 2152#64, 2032)) :
    ∃ z ∈ connectScratch r, Part q z := ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), part⟩

/-- The other parts are in the stack. -/
theorem connectKept_part : ∀ q ∈ connectFixed r ++ connectVaried r, Part q (connectStack r) := by
  simp only [connectFixed, connectVaried, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by region, by region, by region, by region, by region, by region, by region, by region,
    by region, by region, by region⟩

/-- The parts for calls are apart from the others. -/
theorem connectScratch_apart : ∀ z ∈ connectScratch r, ∀ q ∈ connectFixed r ++ connectVaried r,
    Apart z q := by
  simp only [connectScratch, connectFixed, connectVaried, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by region, by region, by region, by region, by region, by region, by region, by region,
      by region, by region, by region⟩

/-- The parts that the loop updates are apart from the parts that it does not change. -/
theorem connectVaried_apart : ∀ z ∈ connectVaried r, ∀ q ∈ connectFixed r, Apart z q := by
  simp only [connectFixed, connectVaried, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by region, by region, by region, by region, by region, by region⟩

end BtcLean.Impl.ISA.RV64.Chain
