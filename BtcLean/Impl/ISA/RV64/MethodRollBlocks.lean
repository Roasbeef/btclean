import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodAppend

/-!
  # The blocks of btcd's RollN on RV64

  RollN removes the item at an index with nipN and pushes it again. The compiler
  put the code of the push into the method.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Roll

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64RollNBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨104, 16⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The method opens its frame and calls nipN with its own index. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots [] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64RollN)) (run : Runs here (sp + word 104) g s)
    (back : s.regs 1 = link) (at_ : s.regs 10 = stk) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        [(112, 8, stk), (0, 8, link)] cost xs m ∧
      Enters btcdRV64NipNBase (here + 40) sp g m u ∧ u.regs 10 = stk ∧
        u.regs 11 = s.regs 11 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 104 104 back
  rv_step text run [at_]
  rv_put code h text 112 stk rfl
  rv_step text run []
  exact ⟨_, .refl, _, b.turn h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, at_, rfl⟩

/-- The method pushes the removed item and returns nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(112, 8, stk), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64RollN))
    (quiet : Quiet p I start) (even : link &&& ~~~1 = link) (run : Runs (here + 40) sp g s)
    (item : Nip.Popped x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 104) g u ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
      StackStage p H layout rs sp g depth I start first stk main slots
        [(112, 8, stk), (0, 8, link)] cost (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w112 := rv_known% h 112 8 stk
  refine from_pc run.pc ?_
  rv_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  rv_step text run [w112, b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨h.load 112 (by decide) rfl, load8, load0, load16, ?_⟩
  rv_append code quiet text run b free main here 8149552 x item.ptr item.size item.room []
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, trivial, b⟩

/-- The method returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64RollN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 40) sp g s) (bad : s.regs 13 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 104) g u ∧ u.mem = s.mem ∧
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

end BtcLean.Impl.ISA.RV64.Method.Roll
