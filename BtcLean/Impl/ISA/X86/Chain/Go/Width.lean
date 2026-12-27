import BtcLean.Impl.ISA.BlockRules.Sizes
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf

/-!
  # The size of a CompactSize number in compiled Go code on x86-64

  The compiler copies wire.VarIntSerializeSize into each caller. The tactic
  `xgo_width` runs one copy. It follows all branches to the instruction where
  they meet and keeps the result and the listed registers. The tactic
  `xgo_word` proves that a register holds a sum of natural numbers.

  Checked claims:
  * `leads_width`: the four branches meet with the size of the number.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide BlockRules

variable {p : Permissions} {lib : Library} {post : State → Prop} {m : Memory} {pc fs : Word}
  {r : Nat → Word} {f : Flags}

/-- The paths meet at `at_` with the size of `n` in the register `d`. The
memory and the listed registers are the same. -/
theorem leads_width (at_ : Word) (d n : Nat) (l : List Nat)
    (path : Leads p lib ⟨pc, r, f, m, fs⟩ fun t => t.pc = at_ ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs d = BitVec.ofNat 64 (width n) ∧ Keeps l t.regs r)
    (next : ∀ q g, q d = BitVec.ofNat 64 (width n) → Keeps l q r →
      Leads p lib ⟨at_, q, g, m, fs⟩ post) :
    Leads p lib ⟨pc, r, f, m, fs⟩ post := by
  refine path.bind fun t h => ?_
  obtain ⟨_, q, g, _, _⟩ := t
  obtain ⟨rfl, rfl, rfl, value, kept⟩ := h
  exact next q g value kept

/-- Prove that a register holds this sum of numbers. The listed definitions
are unfolded. -/
syntax "xgo_word" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| xgo_word) => `(tactic| xgo_word [])
  | `(tactic| xgo_word [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| (try simp only [↓readPut, readKnown]) <;> try
      (apply BitVec.eq_of_toNat_eq
       simp only [BitVec.toNat_add, BitVec.toNat_ofNat, $[$ts:term],*]
       omega))

/-- Follow the branches up to the address `stop`. -/
partial def widthPath (stop : Nat) (cut : TSyntax `num) : TacticM Unit := do
  let goal ← getMainGoal
  match ← programCounter goal with
  | none =>
    evalTactic (← `(tactic| refine leads_branch (fun h => ?_) (fun h => ?_)))
    let sides ← getGoals
    let mut open_ := []
    for side in sides do
      setGoals [side]
      widthPath stop cut
      open_ := open_ ++ (← getGoals)
    setGoals open_
  | some at_ =>
    if at_ = stop then
      evalTactic (← `(tactic|
        (refine Leads.done ⟨rfl, rfl, rfl, ?_, by dsimp only; x_keeps⟩
         simp only [↓readPut, readKnown, width, BitVec.toNat_ushiftRight,
          BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at *
         congr 1
         split_ifs <;> omega)))
    else
      evalTactic (← `(tactic| xgo_run $cut))
      widthPath stop cut

/-- Run the copy of VarIntSerializeSize at the current address up to the
offset `j`. The register `d` then has the size of `n`. Only the listed
registers keep their values. -/
elab "xgo_width " j:num d:num n:term:max " [" l:num,* "]" " with " q:ident h:ident : tactic => do
  let goal ← getMainGoal
  let others := (← getGoals).tail
  let some at_ ← programCounter goal | throwError "the address is not a literal"
  let some (_, start, _) ← goal.withContext (loadedAt at_)
    | throwError "no image has the address {at_}"
  let stop := start + j.getNat
  let target := Syntax.mkNumLit (toString stop)
  evalTactic (← `(tactic| refine leads_width (BitVec.ofNat 64 $target) $d $n [$l,*] ?_ ?_))
  let [path, next] ← getGoals | throwError "unexpected goals"
  setGoals [path]
  widthPath stop j
  let open_ ← getGoals
  setGoals [next]
  let id := mkIdent `kept
  evalTactic (← `(tactic| intro $q flags $h $id))
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.Go
