import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of OP_FROMALTSTACK on x86-64

  The function removes the top item of the altstack with nipN and pushes it to the
  main stack. The compiler put the code of the push into the function.
-/

namespace BtcLean.Impl.ISA.X86.FromAlt

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64OpFromAltStackBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨96, 40⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {rs : List (Word × Nat)} {s : State}

/-- The function opens its frame and calls nipN with the index zero. -/
theorem asks (b : Stage p H layout rs sp g depth I start first [(96, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpFromAltStack)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 96) g s) (at_ : s.regs 6 = vm)
    (read : Span p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(136, 8, vm), (96, 8, link)] 0 m ∧
      Enters btcdAMD64NipNBase (here + 42) sp g m u ∧ u.regs 0 = vm + 320 ∧ u.regs 3 = 0 := by
  subst at_
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 96 88 [(96, 8, link)]
  go_put user code h text 136 8 (s.regs 6) rfl
  go_step text run []
  refine ⟨user.read read, ?_⟩
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The function pushes the removed item to the main stack and returns nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots
      [(136, 8, vm), (96, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OpFromAltStack)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 42) sp g s)
    (item : Nip.Popped x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 104) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots
        [(136, 8, vm), (96, 8, link)] cost (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w136 := known% h 136 8 vm
  have ⟨load16, load8, load0⟩ := b.loads user
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : vm + 288 + 8 = vm + 296 := by bv_decide
  have e16 : vm + 288 + 16 = vm + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  go_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  go_step text run [w136, limit, count, b.holds.table, next_count]
  refine ⟨h.get user 136 8 (by decide), load16, load8, load0, ?_⟩
  go_append user code quiet text run b free here 8674768 x item.ptr item.size item.room
  have k := b.stage.kept
  have ret := known% k 96 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 88 8 (by decide), k.get user 96 8 (by decide),
    by rwa [show readLE _ (sp + 96#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

/-- The function returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(96, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpFromAltStack)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 42) sp g s) (bad : s.regs 7 ≠ 0) :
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

end BtcLean.Impl.ISA.X86.FromAlt
