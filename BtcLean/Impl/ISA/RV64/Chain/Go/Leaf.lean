import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # Go functions without a frame

  A small function that calls nothing opens no frame. The tactic `go_leaf`
  takes the place of `go_start` for it. The tactic `go_word` proves that a
  register holds a sum of natural numbers.

  Checked claims:
  * `count_le`, `count_lt`: the signed comparison of two lengths compares the
    numbers.
  * `count_ne_zero`: the word of a positive length is not zero.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open Lean Meta Elab Tactic
open Wide

/-- A signed comparison of two lengths compares the numbers. -/
theorem count_le {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).toInt ≤ (BitVec.ofNat 64 b).toInt ↔ a ≤ b := by
  rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toInt_eq_toNat_of_lt] <;>
    simp only [BitVec.toNat_ofNat] <;> omega

/-- The strict comparison does so, too. -/
theorem count_lt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt ↔ a < b := by
  rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toInt_eq_toNat_of_lt] <;>
    simp only [BitVec.toNat_ofNat] <;> omega

/-- The word of a positive length is not zero. -/
theorem count_ne_zero {n : Nat} (small : n < 2 ^ 63) (pos : 0 < n) : BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- Enter a function that opens no frame. -/
elab "go_leaf" : tactic => do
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
     have $(id `link) := ($ready).link)))

/-- Prove that a register holds this sum of numbers. The listed definitions
are unfolded. -/
syntax "go_word" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| go_word) => `(tactic| go_word [])
  | `(tactic| go_word [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| (try simp only [↓readPut, readKnown]) <;> try
      (apply BitVec.eq_of_toNat_eq
       simp only [BitVec.toNat_add, BitVec.toNat_ofNat, $[$ts:term],*]
       omega))

end BtcLean.Impl.ISA.RV64.Go
