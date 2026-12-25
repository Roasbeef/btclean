import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodAppend

/-!
  # The blocks of OP_FROMALTSTACK on RV64

  The function removes the top item of the altstack with nipN and pushes it to the
  main stack. The compiler put the code of the push into the function.
-/

namespace BtcLean.Impl.ISA.RV64.Method.FromAlt

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64OpFromAltStackBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨104, 40⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The function opens its frame and calls nipN with the index zero. -/
theorem asks (b : Stage p H layout rs sp g depth I start first [] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpFromAltStack)) (run : Runs here (sp + word 104) g s)
    (back : s.regs 1 = link) (at_ : s.regs 14 = vm) (read : Span p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(144, 8, vm), (0, 8, link)] 0 m ∧
      Enters btcdRV64NipNBase (here + 62) sp g m u ∧ u.regs 10 = vm + 320 ∧ u.regs 11 = 0 := by
  subst at_
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 104 104 back
  rv_step text run []
  rv_put code h text 144 (s.regs 14) rfl
  rv_step text run []
  refine ⟨⟨by omega, read⟩, ?_⟩
  exact ⟨_, .refl, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The function pushes the removed item to the main stack and returns nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots
      [(144, 8, vm), (0, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdRV64OpFromAltStack))
    (quiet : Quiet p I start) (even : link &&& ~~~1 = link) (run : Runs (here + 62) sp g s)
    (item : Nip.Popped x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 104) g u ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots
        [(144, 8, vm), (0, 8, link)] cost (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w144 := rv_known% h 144 8 vm
  have ⟨load8, load0, load16⟩ := b.loads
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : vm + 288 + 8 = vm + 296 := by bv_decide
  have e16 : vm + 288 + 16 = vm + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  rv_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  rv_step text run [w144, limit, count, b.holds.table, next_count]
  refine ⟨h.load 144 (by decide) rfl, load8, load0, load16, ?_⟩
  rv_append code quiet text run b free main here 8192048 x item.ptr item.size item.room [e8]
  have ⟨back, read⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, trivial, b⟩

/-- The function returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpFromAltStack)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 62) sp g s) (bad : s.regs 13 ≠ 0) :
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

end BtcLean.Impl.ISA.RV64.Method.FromAlt
