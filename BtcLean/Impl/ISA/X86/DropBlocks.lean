import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # The blocks of btcd's DropN on x86-64

  DropN calls nipN with the index zero for each item that it removes. It keeps
  the number of remaining items in its frame.
-/

namespace BtcLean.Impl.ISA.X86.Drop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64DropNBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨56, 16⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {rs : List (Word × Nat)} {s : State}

/-- The method opens its frame and goes to the test of its loop. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(56, 8, link)] cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p)
    (run : Runs here (sp + word 56) g s) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 k) (some' : 0 < k) (small : k < 2 ^ 31) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots
        [(64, 8, stk), (56, 8, link)] cost xs u.mem ∧
      Runs (here + 103) sp g u ∧ u.regs 0 = stk ∧
      (u.regs 3).truncate 32 = BitVec.ofNat 32 k := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 56 48 [(56, 8, link)]
  rw [count, count_int small, ite_eq_right (by simp; omega)]
  go_step text run [at_]
  go_put user code h text 64 8 stk rfl
  go_step text run []
  exact ⟨by dsimp only; decide, _, .refl, b.turn h, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    at_, count⟩

/-- The loop is over, and the method returns nil. -/
theorem stops
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(64, 8, stk), (56, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 103) sp g s)
    (count : (s.regs 3).truncate 32 = 0#32) :
    CheckedArrives p s fun u => Runs link (sp + word 64) g u ∧ u.mem = s.mem ∧ u.regs 0 = 0 ∧
      u.regs 3 = 0 := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 56 8 link
  refine from_pc run.pc ?_
  go_step text run [count]
  rw [ite_eq_left (by decide)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 48 8 (by decide), k.get user 56 8 (by decide),
    by rwa [show readLE s.mem (sp + 56#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The method asks nipN for the top item. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(64, 8, stk), (56, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 103) sp g s) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 (k + 1)) (small : k + 1 < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        [(20, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64), (64, 8, stk), (56, 8, link)] cost xs
        m ∧
      Enters btcdAMD64NipNBase (here + 119) sp g m u ∧ u.regs 0 = stk ∧
      ((u.regs 3).truncate 32).toInt = 0 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [count]
  rw [count_int small, ite_eq_right (by simp)]
  go_step text run [count]
  refine h.put user code 20 4 (x := (BitVec.ofNat 32 (k + 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ count)
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, b.turn h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, at_, rfl⟩

/-- The method counts one removed item. -/
theorem counts
    (b : StackStage p H layout rs sp g depth I start first stk main slots
        [(20, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64), (64, 8, stk), (56, 8, link)] cost xs
        s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p)
    (run : Runs (here + 119) sp g s) (fine : s.regs 7 = 0) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 103) sp g u ∧ u.regs 0 = stk ∧
      (u.regs 3).truncate 32 = BitVec.ofNat 32 k := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w20 := known% h 20 4 ((BitVec.ofNat 32 (k + 1)).zeroExtend 64)
  have w64 := known% h 64 8 stk
  refine from_pc run.pc ?_
  go_step text 103 run [fine]
  rw [ite_eq_left (by decide)]
  go_step text 103 run [w20, w64]
  exact ⟨h.get user 20 4 (by decide), h.get user 64 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, by
      simpa [put] using count_down k⟩

/-- The method returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(56, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 119) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 64) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 7 ∧ u.regs 3 = s.regs 6 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 56 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_right (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 48 8 (by decide), k.get user 56 8 (by decide),
    by rwa [show readLE s.mem (sp + 56#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Drop
