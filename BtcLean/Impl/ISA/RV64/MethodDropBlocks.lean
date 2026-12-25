import BtcLean.Impl.ISA.RV64.MethodOutcome

/-!
  # The blocks of btcd's DropN on RV64

  DropN calls nipN with the index zero for each item that it removes. It keeps
  the number of remaining items in its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Drop

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64DropNBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨56, 16⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {rs : List (Word × Nat)} {s : State}

/-- The method opens its frame and goes to the test of its loop. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DropN)) (run : Runs here (sp + word 56) g s)
    (back : s.regs 1 = link) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 k) (some' : 0 < k) (small : k < 2 ^ 31) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots
        [(64, 8, stk), (0, 8, link)] cost xs u.mem ∧
      Runs (here + 110) sp g u ∧ u.regs 10 = stk ∧
      (u.regs 11).truncate 32 = BitVec.ofNat 32 k := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 56 56 back
  rv_step text run [count, count_wide small]
  rw [word_int (by omega), ite_eq_right (by simp; omega)]
  rv_step text run [at_]
  rv_put code h text 64 stk rfl
  rv_step text run []
  exact ⟨_, .refl, b.turn h, ⟨rfl, rfl, run.thread⟩, at_, count⟩

/-- The loop is over, and the method returns nil. -/
theorem stops
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(64, 8, stk), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DropN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 110) sp g s) (count : (s.regs 11).truncate 32 = 0#32) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧ u.regs 10 = 0 ∧
      u.regs 11 = 0 := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [count]
  rw [ite_eq_left (by decide)]
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- The method asks nipN for the top item. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(64, 8, stk), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64DropN))
    (run : Runs (here + 110) sp g s) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 (k + 1)) (small : k + 1 < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        [(28, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64), (64, 8, stk), (0, 8, link)] cost xs
        m ∧
      Enters btcdRV64NipNBase (here + 128) sp g m u ∧ u.regs 10 = stk ∧
      ((u.regs 11).truncate 32).toInt = 0 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [count, count_wide small]
  rw [word_int (by omega), ite_eq_right (by simp)]
  rv_step text run []
  refine h.put code 28 4 (x := (BitVec.ofNat 32 (k + 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ count)
  rv_step text run []
  exact ⟨_, .refl, _, b.turn h,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, at_, rfl⟩

/-- The method counts one removed item. -/
theorem counts
    (b : StackStage p H layout rs sp g depth I start first stk main slots
        [(28, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64), (64, 8, stk), (0, 8, link)] cost xs
        s.mem)
    (code : Linked p I start (here, btcdRV64DropN))
    (run : Runs (here + 128) sp g s) (fine : s.regs 13 = 0) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 110) sp g u ∧ u.regs 10 = stk ∧
      (u.regs 11).truncate 32 = BitVec.ofNat 32 k := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w28 := rv_known% h 28 4 ((BitVec.ofNat 32 (k + 1)).zeroExtend 64)
  have w64 := rv_known% h 64 8 stk
  refine from_pc run.pc ?_
  rv_step text 110 run [fine]
  rw [ite_eq_left (by decide)]
  rv_step text 110 run [w28, w64]
  exact ⟨h.get 28 4 (by decide) rfl (by decide) (by decide), h.load 64 (by decide) rfl, _, .refl,
    rfl, ⟨rfl, run.stack, run.thread⟩, rfl, signed_down k⟩

/-- The method returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64DropN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 128) sp g s) (bad : s.regs 13 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 10 = s.regs 13 ∧ u.regs 11 = s.regs 14 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_right (by simpa using bad)]
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Method.Drop
