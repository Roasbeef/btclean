import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # Go functions without a frame

  A small function that calls nothing opens no frame. The tactic `go_leaf`
  takes the place of `go_start` for it. The tactic `go_word` proves that a
  register holds a sum of natural numbers. `go_hold` adds an input to the ranges
  that calls leave alone, and `go_next` names the state behind a call.

  Checked claims:
  * `count_le`, `count_lt`: the signed comparison of two lengths compares the
    numbers.
  * `count_ne_zero`: the word of a positive length is not zero.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open Lean Meta Elab Tactic
open Wide
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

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

/-- Every call leaves the inputs alone. -/
theorem Now.held_input {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k : Nat}
    {w l n : List (Word × Nat)} {m : Memory} {s : Word × Nat} (now : Now G S A sp depth w l n k m)
    (own : Within S.I s) : Held G sp m s := fun x hit =>
  ⟨now.world.live x (own x hit), now.world.plain x (own x hit),
    (now.world.off x (own x hit)).imp_right now.stack.high.trans⟩

/-- Enter a function that opens no frame. -/
elab (name := goLeafTactic) "go_leaf" : tactic => do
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

/-- Add an input range to the ranges that calls leave alone. -/
macro "go_hold " own:term : tactic => do
  let now := mkIdent `now
  `(tactic| replace $now := ($now).hold (($now).held_input $own))

/-- Settle a condition on the arguments of `Sprintf`. All of them are numbers
of eight bytes. -/
macro (name := goPrintsTactic) "go_prints" : tactic => `(tactic| first
  | (simp only [Nat.reduceMul]; region; done)
  | (intro i lt
     interval_cases i <;>
       simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, addLiterals,
         BitVec.add_zero] <;>
       exact .number _ 8 (by decide) (by region) (by region)))

/-- Name the state behind a call whose rule has been applied by hand. The names
are those of the new registers, the new memory and the result. -/
macro "go_next " q:ident heap:ident pat:rcasesPat : tactic => do
  let id := mkIdent
  `(tactic|
    (clear $(id `now) $(id `still)
     intro $q $heap top thread $(id `was) $(id `now) $(id `still) $(id `spares) out frozen
     replace out := And.intro out True.intro
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id `spares):ident out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     obtain ⟨$pat, -⟩ := out
     go_new))

end BtcLean.Impl.ISA.RV64.Go
