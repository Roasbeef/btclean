import BtcLean.Impl.ISA.LoopPick
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodAppend

/-!
  # The blocks of OP_ROLL on RV64

  The function pops the index with PopInt, limits it to 32 bits and calls RollN.
-/

namespace BtcLean.Impl.ISA.RV64.Method.RollIndex

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64OpRollBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨32, 40⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm link : Word} {n : Int}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)} {s : State}

/-- The function opens its frame and calls PopInt. -/
theorem asks (b : Stage p H layout rs sp g depth I start first [] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpRoll)) (run : Runs here (sp + word 32) g s)
    (back : s.regs 1 = link) (at_ : s.regs 14 = vm) (read : Span p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(24, 8, vm + 288), (0, 8, link)] 0 m ∧
      Enters btcdRV64StackPopIntBase (here + 58) sp g m u ∧ u.regs 10 = vm + 288 := by
  subst at_
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 32 32 back
  rv_step text run []
  refine ⟨⟨by omega, by simpa using read⟩, ?_⟩
  rv_put code h text 24 (s.regs 14 + 288) rfl
  rv_step text run []
  exact ⟨_, .refl, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, rfl⟩

/-- The function passes a small index on to RollN. -/
theorem passes
    (b : Stage p H layout rs sp g depth I start first [(24, 8, vm + 288), (0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpRoll)) (run : Runs (here + 58) sp g s)
    (value : s.regs 10 = BitVec.ofInt 64 n) (nil : s.regs 11 = 0) (small : n.natAbs < 2 ^ 31) :
    CheckedArrives p s fun u => Enters btcdRV64RollNBase (here + 102) sp g s.mem u ∧
      u.regs 10 = vm + 288 ∧ ((u.regs 11).truncate 32).toInt = n := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w24 := rv_known% h 24 8 (vm + 288)
  refine from_pc run.pc ?_
  rv_step text run [nil]
  rw [ite_eq_right (by decide)]
  rv_step text run [value]
  have same : (BitVec.ofInt 64 n).toInt = n := BitVec.toInt_ofInt_eq_self (by decide)
    (by omega) (by omega)
  rw [ite_eq_left (decide_eq_true (by
    rw [same]
    refine (show n ≤ 2147483647 by omega).trans_eq ?_
    decide))]
  rv_step text run []
  rw [ite_eq_left (decide_eq_true (by
    rw [value, same]
    refine Eq.trans_le ?_ (show -2147483648 ≤ n by omega)
    decide))]
  rv_step text run [w24]
  refine ⟨h.load 24 (by decide) rfl, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    rfl, ?_⟩
  exact (congrArg (fun w : Word => (w.truncate 32).toInt) value).trans (Loop.low_index small)

/-- The function returns the error of PopInt. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpRoll)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 58) sp g s) (bad : s.regs 11 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧ u.mem = s.mem ∧
      u.regs 10 = s.regs 11 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_left (by simpa using bad)]
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- The function returns the result of RollN. -/
theorem ends (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpRoll)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 102) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧ u.mem = s.mem ∧
      u.regs 10 = s.regs 10 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Method.RollIndex
