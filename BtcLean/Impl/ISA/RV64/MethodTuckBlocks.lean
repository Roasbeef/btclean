import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodAppend
import BtcLean.Impl.ISA.RV64.MethodTuckItems

/-!
  # The blocks of btcd's Tuck on RV64

  Tuck pops two items. Then it pushes the first one, the second one and the
  first one again. The compiler put the code of the three pushes into the
  method.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Tuck

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64TuckBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨128, 8⟩

/-- The words that the method saves after the first pop. -/
def saved (link stk : Word) (x : Item) : Segwit.Fields :=
  [(120, 8, x.ptr), (88, 8, word x.bytes.length), (104, 8, word x.cap), (136, 8, stk),
    (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x y : Item} {rs : List (Word × Nat)} {s : State}

/-- The method opens its frame and asks nipN for the top item. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64Tuck)) (run : Runs here (sp + word 128) g s)
    (back : s.regs 1 = link) (at_ : s.regs 10 = stk) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        [(136, 8, stk), (0, 8, link)] cost xs m ∧
      Enters btcdRV64NipNBase (here + 38) sp g m u ∧ u.regs 10 = stk ∧
      ((u.regs 11).truncate 32).toInt = 0 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 128 128 back
  rv_step text run [at_]
  rv_put code h text 136 stk rfl
  rv_step text run []
  exact ⟨_, .refl, _, b.turn h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, at_, rfl⟩

/-- The method saves the first item and asks nipN for the next one. -/
theorem again
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(136, 8, stk), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64Tuck)) (run : Runs (here + 38) sp g s)
    (item : Nip.Popped x s.regs) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost xs
        m ∧
      Enters btcdRV64NipNBase (here + 58) sp g m u ∧ u.regs 10 = stk ∧
      ((u.regs 11).truncate 32).toInt = 0 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  rv_step text run []
  rv_put code h text 104 (word x.cap) item.room
  rv_step text run []
  rv_put code h text 88 (word x.bytes.length) item.size
  rv_step text run []
  rv_put code h text 120 x.ptr item.ptr
  have w136 := rv_known% h 136 8 stk
  rv_step text run [w136]
  exact ⟨h.load 136 (by decide) rfl, _, .refl, _, b.turn h,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The method pushes the first item. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost xs
      s.mem)
    (code : Linked p I start (here, btcdRV64Tuck)) (quiet : Quiet p I start)
    (run : Runs (here + 58) sp g s) (item : Nip.Popped y s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 222) sp g u ∧ Both stk x y u.regs ∧
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
        (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  rv_step text run []
  rv_put code h text 80 (word y.bytes.length) item.size
  rv_step text run []
  rv_put code h text 96 (word y.cap) item.room
  rv_step text run []
  rv_put code h text 112 y.ptr item.ptr
  rv_forget h (saved link stk x)
  have w136 := rv_known% h 136 8 stk
  have b := b.turn h
  rv_step text run [w136, b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨h.load 136 (by decide) rfl, load8, load0, load16, ?_⟩
  rw [ite_eq_left (fits_array free b.owned.small)]
  rv_step text run []
  refine b.pushCount code x rfl rfl fun _ w text => ?_
  have k := w.stage.kept
  have w88 := rv_known% k 88 8 (word x.bytes.length)
  rv_step text run [by_24, Nip.below_slot main, w88]
  refine ⟨k.load 88 (by decide) rfl, ?_⟩
  refine b.pushSize w free code rfl rfl fun _ w text => ?_
  have k := w.stage.kept
  have w104 := rv_known% k 104 8 (word x.cap)
  rv_step text run [by_24, Nip.below_slot main, w104]
  refine ⟨k.load 104 (by decide) rfl, ?_⟩
  refine b.pushRoom w free code rfl rfl fun _ w text => ?_
  have k := w.stage.kept
  have w120 := rv_known% k 120 8 x.ptr
  have flag : here + (182#64 + (8208384 + 18446744073709551546#64)) = btcdRV64Barrier := by decide
  rv_step text run []
  simp only [BitVec.reduceNeg, flag, quiet.now k.frame]
  rw [ite_eq_right (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [w120]
  refine ⟨k.load 120 (by decide) rfl, ?_⟩
  rv_step text run [Nip.below_slot main]
  refine b.pushAddress w free code rfl rfl fun _ b _ text => ?_
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩,
    ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, item.ptr, item.size, item.room⟩, b⟩

/-- The method pushes the second item and the first one again. -/
theorem ends
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost xs
      s.mem)
    (code : Linked p I start (here, btcdRV64Tuck)) (quiet : Quiet p I start)
    (even : link &&& ~~~1 = link) (run : Runs (here + 222) sp g s) (r : Both stk x y s.regs)
    (free : xs.length + 1 < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
        (x :: y :: xs) u.mem := by
  obtain rfl := r.stack
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have free1 : xs.length < slots := by omega
  have free2 : (y :: xs).length < slots := free
  refine from_pc run.pc ?_
  rv_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨load8, load0, load16, ?_⟩
  rv_append code quiet text run b free1 main here 8208496 y r.second.1 r.second.2.1 r.second.2.2
    [r.step]
  rv_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load8, load0, load16⟩ := b.loads
  refine ⟨load8, load0, load16, ?_⟩
  rv_append code quiet text run b free2 main here 8208496 x r.first.1 r.first.2.1 r.first.2.2
    [r.step]
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, trivial, b⟩

/-- The method returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64Tuck)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 38) sp g s ∨ Runs (here + 58) sp g s) (bad : s.regs 13 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 10 = s.regs 13 ∧ u.regs 11 = s.regs 14 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  rcases run with run | run <;>
  · refine from_pc run.pc ?_
    rv_step text run []
    rw [ite_eq_left (by simpa using bad)]
    rv_step text run [back, even]
    exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Method.Tuck
