import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.MethodAppend

/-!
  # The blocks of OP_SIZE on RV64

  The function reads the length of the top item and pushes it with PushInt. The
  compiler put the code of the read and of the error into the function.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Size

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64OpSizeBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨48, 40⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {xs : List Item} {x : Item} {s : State}

/-- The function calls PushInt with the length of the top item. -/
theorem measures
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [] cost (x :: xs)
      s.mem)
    (code : Linked p I start (here, btcdRV64OpSize)) (run : Runs here (sp + word 48) g s)
    (back : s.regs 1 = link) (at_ : s.regs 14 = vm) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 m ∧
      Enters btcdRV64PushIntBase (here + 162) sp g m u ∧ u.regs 10 = vm + 288 ∧
        u.regs 11 = word x.bytes.length := by
  subst at_
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 48 48 back
  have b := b.turn h
  have fit := b.owned.small
  have few := b.holds.room
  have count := b.holds.count
  have ⟨load8, load0, _⟩ := b.loads
  have e8 : s.regs 14 + 288 + 8 = s.regs 14 + 296 := by bv_decide
  rw [e8] at load8 count
  rw [List.length_cons] at few
  have ⟨_, own, order, item⟩ := b.above (hi := [])
  have low : (word (xs.length + 1)).truncate 32 = BitVec.ofNat 32 (xs.length + 1) := by
    simp [word]
  rw [List.nil_append, List.length_cons] at order
  rv_step text run [count, List.length_cons, low, count_wide (show xs.length + 1 < 2 ^ 31 by omega)]
  refine ⟨load8, ?_⟩
  rw [word_int (by omega), ite_eq_right (by simp)]
  rv_step text run [own]
  rw [order, ite_eq_right (by decide)]
  rv_step text run [b.holds.table, times_24, by_24, Nip.below_slot main]
  have inside := (b.owned.slot (d := xs.length) (by omega)).read
  refine ⟨load0, ⟨lined_add (b.owned.even _) (by decide), inside.field 8 8 (by decide)⟩, ?_⟩
  rv_step text run []
  rv_step text run []
  exact ⟨_, .refl, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, rfl, item.2.1⟩

/-- The stack is empty, so the function builds the error in its frame and
converts it. -/
theorem complains
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [] cost []
      s.mem)
    (code : Linked p I start (here, btcdRV64OpSize)) (run : Runs here (sp + word 48) g s)
    (back : s.regs 1 = link) (at_ : s.regs 14 = vm) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(40, 8, word 31), (32, 8, ptr), (24, 8, word 28), (0, 8, link)] 0 m ∧
      Enters btcdRV64ConvTTrampolineBase (here + 124) sp g m u ∧
      u.regs 10 = btcdRV64ScriptErrorTypeBase ∧ u.regs 11 = sp + word 24 := by
  subst at_
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 48 48 back
  have b := b.turn h
  have fit := b.owned.small
  have few := b.holds.room
  have count := b.holds.count
  have ⟨load8, load0, _⟩ := b.loads
  have e8 : s.regs 14 + 288 + 8 = s.regs 14 + 296 := by bv_decide
  rw [e8] at load8 count
  rv_step text run [count, List.length_nil]
  refine ⟨load8, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_step text run []
  rv_put code h text 88 (s.regs 14) rfl
  replace h := h.forget (l' := [(0, 8, link)]) (by simp)
  rv_step text run []
  rv_put code h text 24 (word 28) rfl
  rv_step text run []
  rv_put code h text 32 _ rfl
  rv_step text run []
  rv_put code h text 40 (word 31) rfl
  rv_step text run []
  exact ⟨_, .refl, _, _, h, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩,
    show here + 2422584#64 = btcdRV64ScriptErrorTypeBase by decide, rfl⟩

/-- The function returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpSize)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 124) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 48) g u ∧ u.mem = s.mem ∧
      u.regs 10 = btcdRV64ErrorITabBase := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run []
  refine ⟨k.load 88 (by decide) rfl, ?_⟩
  have table : here + (3187512 : Word) = btcdRV64ErrorITabBase := by decide
  rv_step text run [table, back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- The function returns nil after PushInt. -/
theorem ends (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64OpSize)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 162) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 48) g u ∧ u.mem = s.mem ∧
      u.regs 10 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Method.Size
