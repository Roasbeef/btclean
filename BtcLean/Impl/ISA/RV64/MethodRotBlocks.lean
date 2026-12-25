import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodAppend

/-!
  # The blocks of btcd's RotN on RV64

  RotN moves the item at the index 3n less one to the top, and it does this n
  times. The compiler put the code of the push into the method.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Rot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64RotNBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨136, 16⟩

/-- The words that the loop keeps: the index, the stack and the return
address. -/
def kept (link stk : Word) (i : Nat) : Segwit.Fields :=
  [(84, 4, (BitVec.ofNat 32 i).zeroExtend 64), (144, 8, stk), (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost i k n : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The index as the code computes it. -/
theorem index_low {v : Word} (count : v.truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) :
    (((3 * v).truncate 32).signExtend 64 + -1).truncate 32 = BitVec.ofNat 32 (3 * n - 1) := by
  have eq : BitVec.ofNat 32 (3 * n - 1) = 3 * BitVec.ofNat 32 n - 1 := by
    bv_omega
  rw [eq, ← count]
  bv_decide

/-- The method computes the index and goes to the test of its loop. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64RotN)) (run : Runs here (sp + word 136) g s)
    (back : s.regs 1 = link) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) (small : n < 2 ^ 31) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk (3 * n - 1))
        cost xs u.mem ∧
      Runs (here + 130) sp g u ∧ u.regs 10 = stk ∧
      (u.regs 11).truncate 32 = BitVec.ofNat 32 n ∧
      (u.regs 5).truncate 32 = BitVec.ofNat 32 (3 * n - 1) := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 136 128 back
  rv_step text run [count, count_wide small]
  rw [word_int (by omega), ite_eq_right (by simp; omega)]
  rv_step text run [at_]
  rv_put code h text 144 stk rfl
  rv_step text run []
  refine h.put code 84 4 (x := (BitVec.ofNat 32 (3 * n - 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ (index_low count some'))
  rv_step text run []
  exact ⟨_, .refl, b.turn h, ⟨rfl, rfl, run.thread⟩, at_, count, index_low count some'⟩

/-- The loop is over, and the method returns nil. -/
theorem stops
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost xs
      s.mem)
    (code : Linked p I start (here, btcdRV64RotN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 130) sp g s) (count : (s.regs 11).truncate 32 = 0#32) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧ u.regs 10 = 0 ∧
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

/-- The method asks nipN for the item at the index. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost xs
      s.mem)
    (code : Linked p I start (here, btcdRV64RotN))
    (run : Runs (here + 130) sp g s) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 (k + 1)) (small : k + 1 < 2 ^ 31)
    (index : (s.regs 5).truncate 32 = BitVec.ofNat 32 i) (low : i < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        ((80, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk i) cost xs m ∧
      Enters btcdRV64NipNBase (here + 146) sp g m u ∧ u.regs 10 = stk ∧
      ((u.regs 11).truncate 32).toInt = i := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [count, count_wide small]
  rw [word_int (by omega), ite_eq_right (by simp)]
  rv_step text run []
  refine h.put code 80 4 (x := (BitVec.ofNat 32 (k + 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ count)
  rv_step text run []
  exact ⟨_, .refl, _, b.turn h, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, at_,
    (congrArg BitVec.toInt index).trans (count_int low)⟩

/-- The method pushes the removed item and counts it. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      ((80, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk i) cost xs s.mem)
    (code : Linked p I start (here, btcdRV64RotN)) (quiet : Quiet p I start)
    (run : Runs (here + 146) sp g s) (item : Nip.Popped x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 130) sp g u ∧ u.regs 10 = stk ∧
      (u.regs 11).truncate 32 = BitVec.ofNat 32 k ∧ (u.regs 5).truncate 32 = BitVec.ofNat 32 i ∧
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost
        (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w144 := rv_known% h 144 8 stk
  refine from_pc run.pc ?_
  rv_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  rv_step text run [w144, b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨h.load 144 (by decide) rfl, load8, load0, load16, ?_⟩
  rv_append code quiet text run b free main here 8150648 x item.ptr item.size item.room []
  have k' := b.stage.kept
  have w80 := rv_known% k' 80 4 ((BitVec.ofNat 32 (k + 1)).zeroExtend 64)
  have w84 := rv_known% k' 84 4 ((BitVec.ofNat 32 i).zeroExtend 64)
  have w144 := rv_known% k' 144 8 stk
  rv_step text 130 run [w80, w84, w144]
  exact ⟨k'.get 80 4 (by decide) rfl (by decide) (by decide),
    k'.get 84 4 (by decide) rfl (by decide) (by decide), k'.load 144 (by decide) rfl, _, .refl,
    ⟨rfl, run.stack, run.thread⟩, rfl, signed_down k, by
      simp [Btcd.RiscV.put, low_wide],
    b.forget fun _ mem => .tail _ mem⟩

/-- The method returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64RotN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 146) sp g s) (bad : s.regs 13 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧
      u.regs 10 = s.regs 13 ∧ u.regs 11 = s.regs 14 := by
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

end BtcLean.Impl.ISA.RV64.Method.Rot
