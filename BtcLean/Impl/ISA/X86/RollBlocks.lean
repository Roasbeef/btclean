import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of btcd's RollN on x86-64

  RollN removes the item at an index with nipN and pushes it again. The compiler
  put the code of the push into the method.
-/

namespace BtcLean.Impl.ISA.X86.Roll

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64RollNBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨96, 16⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The method opens its frame and calls nipN with its own index. -/
theorem asks
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(96, 8, link)] cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64RollN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 96) g s) (at_ : s.regs 0 = stk) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        [(104, 8, stk), (96, 8, link)] cost xs m ∧
      Enters btcdAMD64NipNBase (here + 28) sp g m u ∧ u.regs 0 = stk ∧ u.regs 3 = s.regs 3 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 96 88 [(96, 8, link)]
  rw [at_]
  go_put user code h text 104 8 stk rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, b.turn h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, at_, rfl⟩

/-- The method pushes the removed item and returns nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(104, 8, stk), (96, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64RollN)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 28) sp g s)
    (item : Nip.Popped x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 104) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      StackStage p H layout rs sp g depth I start first stk main slots
        [(104, 8, stk), (96, 8, link)] cost (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w104 := known% h 104 8 stk
  refine from_pc run.pc ?_
  go_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  go_step text run [w104, b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨h.get user 104 8 (by decide), load16, load8, load0, ?_⟩
  go_append user code quiet text run b free here 8622896 x item.ptr item.size item.room
  have k := b.stage.kept
  have ret := known% k 96 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 88 8 (by decide), k.get user 96 8 (by decide),
    by rwa [show readLE _ (sp + 96#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

/-- The method returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(96, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64RollN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 28) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 104) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 7 ∧ u.regs 3 = s.regs 6 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 96 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 88 8 (by decide), k.get user 96 8 (by decide),
    by rwa [show readLE s.mem (sp + 96#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Roll
